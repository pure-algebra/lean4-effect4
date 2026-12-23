#!/usr/bin/env python3
"""status: one screen of what is true at HEAD, measured, never hand-written.

    HEAD and the uncommitted paths; the last battery build against the Lean sources changed
    since; the size of Lake's artifact cache and the part no build directory uses; which check
    and generation markers are fresh against the inputs the Makefile names
    for them; the committed generated files that differ from HEAD; the semantics claims by
    status (generated/semantics.md); the open planned goals (proof_goal); the law graph's
    duplicate statements (.lake/gen/statement-census.txt, `make statement-census`); the decision
    registers and the counterexample register by status; the stale references in the
    authority documents (scripts/lib/doc_refs.py).

No Lean compilation runs. Content-keyed markers compare their recorded inputs and tool identities.
Other generation markers use GNU make's database (`make -pn`) and prerequisite times.
The inventories are recomputed and compared. An unreadable semantics report refuses.
`make status` runs this reader.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from collections import Counter
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts" / "lib"))

from doc_refs import stale_references  # noqa: E402
from build_profile import profile  # noqa: E402
from gate_cache import digest, snapshot  # noqa: E402


class StatusError(Exception):
    """A measurement could not be taken; the report refuses rather than guess."""


def run(*args: str) -> str:
    """The command's standard output; a nonzero exit is a StatusError carrying its diagnostic."""
    done = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
    if done.returncode != 0:
        detail = (done.stderr or done.stdout).strip().splitlines()
        raise StatusError(f"`{' '.join(args)}` exited {done.returncode}: " + (detail[-1] if detail else "no output"))
    return done.stdout


def mtime(path: str) -> float:
    try:
        return os.stat(ROOT / path).st_mtime
    except FileNotFoundError:
        return -1.0


def lean_sources() -> list[str]:
    out = []
    for top in ("src", "Test"):
        for dirpath, _, files in os.walk(ROOT / top):
            for name in files:
                if name.endswith(".lean"):
                    out.append(os.path.relpath(os.path.join(dirpath, name), ROOT))
    return out


def head_line() -> tuple[str, list[str]]:
    branch = run("git", "rev-parse", "--abbrev-ref", "HEAD").strip()
    commit = run("git", "log", "-1", "--format=%h %cs").strip()
    dirty = [line[3:] for line in run("git", "status", "--porcelain").split("\n") if line]
    return f"{branch} @ {commit}", dirty


def make_database() -> tuple[dict[str, list[str]], dict[str, str]]:
    """Every rule `target: prerequisites` make knows (order-only prerequisites dropped, files make
    lists as "Not a target" skipped) and every `NAME := value`."""
    text = run("make", "-pn", "help")
    rules: dict[str, list[str]] = {}
    variables: dict[str, str] = {}
    lines = text.split("\n")
    for i, line in enumerate(lines):
        assignment = re.match(r"^([A-Z_][A-Z0-9_]*) :?= (.*)$", line)
        if assignment:
            variables[assignment.group(1)] = assignment.group(2)
            continue
        if not line or line[0] in "#\t " or (i > 0 and lines[i - 1].startswith("# Not a target")):
            continue
        rule = re.match(r"^([^:=\s][^:=]*?):(?![:=])\s*(.*)$", line)
        if rule and " " not in rule.group(1) and not re.fullmatch(r"\.[A-Z_]+", rule.group(1)):
            rules.setdefault(rule.group(1), rule.group(2).split("|", 1)[0].split())
    missing = [name for name in ("CHECKS", "HERMETIC_GROUPS", "GENERATED_PATHS") if not variables.get(name, "").split()]
    if missing or ".lake/check/roots" not in rules:
        raise StatusError("make's database lacks " + ", ".join(missing or [".lake/check/roots"]) +
                          "; the Makefile changed shape or did not parse")
    return rules, variables


def inventory_fresh(marker: str, current: list[str]) -> bool:
    path = ROOT / marker
    if not path.exists():
        return False
    return path.read_text().split("\n")[:-1] == current or path.read_text().split() == current


def stale_reason(target: str, rules: dict[str, list[str]], inventories: dict[str, list[str]],
                 memo: dict[str, str | None]) -> str | None:
    """Why make would rebuild `target`, or None when it would not: the target is missing, an
    inventory it reads changed, a prerequisite is missing, newer, or itself stale (followed through
    every prerequisite that has a rule, so a stale upstream marker makes its consumers stale)."""
    if target in memo:
        return memo[target]
    memo[target] = None  # a cycle is make's error, not this report's
    key_name = None
    if target.startswith('.lake/check/') and not target.endswith('.json'):
        key_name = Path(target).name.removesuffix('.key')
    elif target.startswith('.lake/gen/'):
        key_name = 'gen-' + Path(target).name
    request_path = ROOT / f'.lake/check/{key_name}.inputs.json'
    if key_name is not None and request_path.is_file():
        try:
            request = json.loads(request_path.read_text(encoding='utf-8'))
            current = snapshot(ROOT, request['inputs'], request['runtime'],
                               request['environment'], request.get('optional', ()))
            if digest(current) != request['key']:
                memo[target] = 'input content or tool identity changed'
            elif not (ROOT / target).is_file():
                memo[target] = 'missing'
            elif target.startswith('.lake/check/') and (ROOT / target).read_text().strip() != request['key']:
                memo[target] = 'no pass for the current key'
        except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
            memo[target] = f'cannot verify the input key: {error}'
        if memo[target] is None:
            for prerequisite in rules.get(f'.lake/check/{key_name}.key', []):
                if prerequisite == 'FORCE':
                    continue
                upstream = stale_reason(prerequisite, rules, inventories, memo)
                if upstream is not None:
                    memo[target] = f'{prerequisite}: {upstream}'
                    break
        return memo[target]
    if target in inventories:
        memo[target] = None if inventory_fresh(target, inventories[target]) else "the inventory changed"
        return memo[target]
    stamp = mtime(target)
    if stamp < 0:
        memo[target] = "missing"
        return memo[target]
    for prerequisite in rules.get(target, []):
        if prerequisite == "FORCE":
            continue
        if prerequisite in rules or prerequisite in inventories:
            upstream = stale_reason(prerequisite, rules, inventories, memo)
            if upstream is not None:
                memo[target] = f"{prerequisite}: {upstream}"
                return memo[target]
        when = mtime(prerequisite)
        if when < 0:
            memo[target] = f"{prerequisite}: missing"
            return memo[target]
        if when > stamp:
            memo[target] = f"{prerequisite} is newer"
            return memo[target]
    return None


def marker_state(marker: str, rules: dict[str, list[str]], inventories: dict[str, list[str]],
                 memo: dict[str, str | None]) -> str:
    if mtime(marker) < 0:
        return "never"
    return "fresh" if stale_reason(marker, rules, inventories, memo) is None else "stale"


def table_rows(path: str) -> list[list[str]]:
    rows = []
    for line in (ROOT / path).read_text().split("\n"):
        if line.startswith("| ") and not line.startswith("| ---"):
            # a `\|` inside a cell is the cell's text, not a column break
            cells = [cell.strip() for cell in re.split(r"(?<!\\)\|", line.strip().strip("|"))]
            rows.append(cells)
    return rows


SEMANTICS = "generated/semantics.md"


def semantics_lines() -> list[str]:
    path = ROOT / SEMANTICS
    if not path.is_file():
        raise StatusError(f"{SEMANTICS} is missing (make gen-semantics)")
    return path.read_text().split("\n")


def unread(what: str) -> StatusError:
    """An empty parse of the semantics report: its format changed under this reader, as it did at
    v6 (decisions row 353), so the report refuses rather than print `none`."""
    fmt = next((line for line in semantics_lines()[:4] if line.startswith("format:")), "no format line")
    return StatusError(f"{SEMANTICS} ({fmt}): {what}; scripts/status.py no longer reads its format")


def report_column(first: str, column: str) -> list[str]:
    """One column of every table of the semantics report whose header opens with `first`, found by
    its header, not by a cell's shape (a name is a code span since v6); a pipe the generator
    escapes stays inside its cell (`tools/Tools/Document.lean`). No row is a refusal."""
    values: list[str] = []
    header: list[str] | None = None
    for line in semantics_lines():
        if not line.startswith("|"):
            header = None
            continue
        cells = [cell.strip() for cell in re.split(r"(?<!\\)\|", line.strip()[1:-1])]
        if header is None:
            header = cells
        elif not line.startswith("| ---") and header[0] == first and column in header and len(cells) == len(header):
            values.append(cells[header.index(column)])
    if not values:
        raise unread(f"no `{first}` table with a `{column}` column")
    return values


def claims() -> Counter:
    """The claims by status: the `Status` column of the concepts' `Claim` tables."""
    return Counter(report_column("Claim", "Status"))


def plan_rows() -> str:
    """The requirement rows of the plan section, by derived status: the `Status` column of the
    `Requirement` table; a requirement reads `proved` or `open` (`tools/Tools/SemanticsDocument.lean`)."""
    return summarise(Counter(report_column("Requirement", "Status")), ("proved", "open"))


def plan_next() -> str:
    """The plan's next goals, as the semantics report renders them (``Next goals (N): `a`, `b` ``);
    a count that differs from the names listed is a refusal."""
    for line in semantics_lines():
        match = re.match(r"Next goals \((\d+)\): (.*)", line)
        if match:
            names = [name.rsplit(".", 1)[-1] for name in re.findall(r"`([^`]+)`", match.group(2))]
            if len(names) != int(match.group(1)):
                raise unread(f"the next goals line counts {match.group(1)} and names {len(names)}")
            return f"{len(names)} next goal(s){': ' + ' '.join(names) if names else ''}"
    raise unread("no `Next goals (N):` line")


STATUS_WORDS = ("open", "ruled", "landed", "basis", "seeded", "reserved", "repaired", "pinned", "retired", "closed")


def status_word(cell: str) -> str:
    """The status a register cell opens with: one of the known words, else `other`."""
    head = cell.replace("*", "").strip().lower()[:24]
    first = re.split(r"[\s,;:(]+", head)[0] if head else ""
    if first == "re-ruled":
        return "ruled"
    return first if first in STATUS_WORDS else "other"


def decisions() -> Counter:
    counts: Counter = Counter()
    for cells in table_rows("docs/core/decisions.md"):
        if cells and re.fullmatch(r"\d+", cells[0]):
            status = next((c for c in reversed(cells) if c), "")
            counts[status_word(status)] += 1
    return counts


def design_issues() -> Counter:
    counts: Counter = Counter()
    for cells in table_rows("docs/DESIGN-ISSUES.md"):
        if cells and cells[0].startswith("DI-") and len(cells) > 3:
            counts[status_word(cells[3])] += 1
    return counts


def counterexamples() -> Counter:
    counts: Counter = Counter()
    for cells in table_rows("Test/Counterexamples/REGISTER.md"):
        if cells and cells[0].strip("`").startswith("E4-") and len(cells) > 1:
            counts[status_word(cells[1])] += 1
    return counts


def planned_goals() -> int:
    """The library's open goals: `proof_goal` declarations under src/ (decisions row 203), with
    their placement on the same line or not (`@[semantics …] proof_goal G : P`, decisions row
    207). The goals in Test/ test the instrument and are not the library's."""
    count = 0
    for path in lean_sources():
        if not path.startswith("src/"):
            continue
        for line in (ROOT / path).read_text().split("\n"):
            if re.match(r"^\s*(?:@\[.*?\]\s*)?proof_goal\s+\S", line):
                count += 1
    return count


CENSUS = ".lake/gen/statement-census.txt"


def statement_census() -> str:
    """The law graph's groups of theorems with one statement, from the last `make statement-census`,
    with its freshness against the law modules."""
    path = ROOT / CENSUS
    if not path.is_file():
        return "never measured (make statement-census)"
    match = re.match(r"#statement_census: (\d+) theorems in (\d+) modules; (\d+) duplicate groups",
                     path.read_text().split("\n")[0])
    if not match:
        raise StatusError(f"{CENSUS}: no `#statement_census:` line; scripts/status.py no longer reads it")
    theorems, modules, groups = match.groups()
    laws = [p for p in lean_sources() if p.startswith("src/Effect4/Laws")]
    fresh = mtime(CENSUS) >= max((mtime(p) for p in laws), default=0.0)
    return (f"{groups} group(s) of theorems with one statement, in {theorems} theorems of {modules} "
            f"law modules; {'fresh' if fresh else 'stale (make statement-census)'}")


def summarise(counts: Counter, order: tuple[str, ...] = ()) -> str:
    keys = [k for k in order if k in counts] + sorted(k for k in counts if k not in order)
    return " · ".join(f"{counts[k]} {k}" for k in keys) if keys else "none"


def lake_cache() -> Path | None:
    """The directory Lake keeps its artifact cache in, chosen as Lake chooses it
    (`Lake/Config/Env.lean`, `addCacheDirs`): `LAKE_CACHE_DIR` when set (empty: no cache), else the
    toolchain's own cache when elan runs Lake, else the system cache."""
    if "LAKE_CACHE_DIR" in os.environ:
        return Path(os.environ["LAKE_CACHE_DIR"]) if os.environ["LAKE_CACHE_DIR"] else None
    try:
        lake = subprocess.run(["elan", "which", "lake"], cwd=ROOT, capture_output=True, text=True)
    except FileNotFoundError:
        lake = None  # no elan on the path: elan does not run Lake, so Lake uses the system cache
    if lake is not None and lake.returncode == 0 and lake.stdout.strip():
        return Path(lake.stdout.strip()).resolve().parent.parent / "lake" / "cache"
    home = os.environ.get("XDG_CACHE_HOME") or str(Path.home() / ".cache")
    return Path(home) / "lake"


def cache_sizes(cache: Path) -> tuple[int, int]:
    """Bytes in the cache, each file once, and bytes in files no other directory links to: what
    `lake cache clean` frees (a restored output is a hard link, so a file a worktree uses survives)."""
    total = unused = 0
    seen: set[int] = set()
    for folder, _, files in os.walk(cache):
        for name in files:
            info = os.lstat(os.path.join(folder, name))
            if info.st_ino in seen:
                continue
            seen.add(info.st_ino)
            total += info.st_size
            if info.st_nlink == 1:
                unused += info.st_size
    return total, unused


def main() -> int:
    rules, variables = make_database()  # first: a failed measurement prints nothing else
    claim_counts, requirements, next_goals = claims(), plan_rows(), plan_next()  # likewise
    head, dirty = head_line()
    print(f"effect4   {head}")
    if dirty:
        shown = ", ".join(dirty[:6]) + (f", +{len(dirty) - 6} more" if len(dirty) > 6 else "")
        print(f"dirty     {len(dirty)}: {shown}")
    else:
        print("dirty     clean")

    sources = sorted(lean_sources())
    battery = ".lake/build/lib/lean/Test/All.trace"
    built = mtime(battery)
    if built < 0:
        print("build     never (lake build)")
    else:
        changed = sum(1 for s in sources if mtime(s) > built)
        when = datetime.fromtimestamp(built).strftime('%Y-%m-%d %H:%M')
        state = "no newer source timestamps" if changed == 0 else f"{changed} source timestamp(s) newer; content may match"
        print(f"build     battery built {when}; {state}")
    log = ROOT / ".lake/gen/build.log"
    last = profile(log) if log.is_file() else None
    if last is not None:
        print(f"profile   last make build: {len(last['times'])} modules rebuilt, {last['summed']:.0f} s summed, "
              f"critical path {last['critical']:.0f} s; slowest {last['ranked'][0][0]} (make build-profile)")
    cache = lake_cache()
    if cache is not None and cache.is_dir():
        total, unused = cache_sizes(cache)
        print(f"cache     {total / 2**30:.1f} GB in Lake's artifact cache, {unused / 2**30:.1f} GB of it used by no "
              f"build directory (lake cache clean frees it; the next build can recompile part of the tree)")

    inventories = {".lake/check/inventory": sources,
                   ".lake/check/paths": run("git", "ls-files").split("\n")[:-1]}
    checks = variables.get("CHECKS", "").split()
    memo: dict[str, str | None] = {}
    states = {name: marker_state(f".lake/check/{name}", rules, inventories, memo) for name in checks}
    by_state: dict[str, list[str]] = {}
    for name, state in states.items():
        by_state.setdefault(state, []).append(name)
    print("checks    " + "; ".join(f"{state}: {' '.join(names)}" for state, names in
                                  sorted(by_state.items(), key=lambda kv: ("fresh", "stale", "never").index(kv[0]))))
    groups = variables.get("HERMETIC_GROUPS", "").split()
    gen_states = {g: marker_state(f".lake/gen/{g}", rules, inventories, memo) for g in groups}
    stale_groups = [g for g, s in gen_states.items() if s != "fresh"]
    generated = variables.get("GENERATED_PATHS", "").split()
    drift = [line[3:] for line in run("git", "status", "--porcelain", "--", *generated).split("\n") if line]
    gen_line = "all groups fresh" if not stale_groups else f"stale: {' '.join(stale_groups)} (make check-gen)"
    drift_line = "no committed generated file differs" if not drift else f"{len(drift)} generated file(s) differ: {' '.join(drift[:4])}"
    print(f"generated {gen_line}; {drift_line}")

    print(f"claims    {summarise(claim_counts, ('proved', 'modulo', 'goal', 'absent', 'refuted', 'assumed'))}  ({SEMANTICS})")
    print(f"goals     {planned_goals()} open planned goal(s) (proof_goal)")
    print(f"plan      requirements {requirements}; {next_goals}  ({SEMANTICS})")
    print(f"duplicate {statement_census()}  ({CENSUS})")
    print(f"decisions {summarise(decisions(), ('open', 'ruled', 'landed'))}  (docs/core/decisions.md)")
    print(f"issues    {summarise(design_issues(), ('open', 'ruled', 'basis'))}  (docs/DESIGN-ISSUES.md)")
    print(f"counterex {summarise(counterexamples(), ('seeded', 'repaired', 'pinned', 'retired'))}  (Test/Counterexamples/REGISTER.md)")
    if "--why" in sys.argv:
        for name in checks:
            if states[name] == "stale":
                print(f"  check-{name}: {stale_reason(f'.lake/check/{name}', rules, inventories, memo)}")
        for g in groups:
            if gen_states[g] == "stale":
                print(f"  gen-{g}: {stale_reason(f'.lake/gen/{g}', rules, inventories, memo)}")
    stale = stale_references(ROOT)
    if stale:
        files = len({s.file for s in stale})
        print(f"docs      {len(stale)} stale reference(s) in {files} document(s) (make check-docs)")
    else:
        print("docs      every path, link, citation and make target resolves")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except StatusError as error:
        print(f"FAIL status: {error}", file=sys.stderr)
        sys.exit(2)
