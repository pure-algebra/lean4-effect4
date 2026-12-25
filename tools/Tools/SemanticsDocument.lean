import Tools.Semantics
import Tools.Document

/-!
# Tools.SemanticsDocument — the semantics report as a document

`Report.document` reads the measured report (`Tools.Semantics.Report`) and builds one
`Tools.Document.Document`; the Markdown committed as `generated/semantics.md` and the HTML page
under `.lake/gen/semantics-report/` are its folds. It displays the report's evidence and assigns
none: every status, statement and edge is the report's.

Each claim keeps its title, its evidence's declaration and module, the goals it rests on, an
absence's reason, an assumption's source and every register record it cites. Each
applicability decision keeps its reason.
-/

namespace Tools.Semantics
open Lean Tools.Document

/-! ## Names as the plan section prints them -/

/-- A list without its repeats, each name at its first place, as `List.eraseDups` gives it, with
a hash set in place of a scan of the names kept so far. -/
def dedup (names : List String) : List String :=
  (names.foldl (init := (#[], ({} : Std.HashSet String))) fun (kept, seen) n =>
    if seen.contains n then (kept, seen) else (kept.push n, seen.insert n)).1.toList

/-- The names that a list of names reaches through `nearestOf`, breadth first, and the names
still queued when the bound ran out. A name is queued once: when it is neither reached nor
queued. So each step reaches one new name, and a bound of the count of distinct names is
enough. A queue that is not empty at the end is answered, never dropped. Before 2026-10-05 the
loop queued a name at every edge into it, and the repeated visits spent the bound: a node
below a shared dependency could be left out (Codex's dogfooding review). -/
def reachThrough (nearestOf : String → List String) (bound : Nat) (start : List String) :
    List String × List String := Id.run do
  let mut reach : Array String := #[]
  let mut todo : Array String := (dedup start).toArray
  -- the queue is `todo` from `head` on; `known` is every name reached or queued
  let mut head := 0
  let mut known : Std.HashSet String := Std.HashSet.ofArray todo
  for _ in [0:bound] do
    let some n := todo[head]? | break
    head := head + 1
    reach := reach.push n
    for d in nearestOf n do
      unless known.contains d do
        known := known.insert d
        todo := todo.push d
  return (reach.toList, (todo.extract head todo.size).toList)

/-- A name by the fewest of its last components that no other name of a list shares. One
component is enough for most names, and `shortName` is that case. Two modules that state a step
of one name need more: `Effect4.Queue.Model.takeStep_types` and
`Effect4.Semaphore.Model.takeStep_types` print as `Queue.Model.takeStep_types` and
`Semaphore.Model.takeStep_types`. A name whose every run of last components another name
shares prints in full. The list is the names that one requirement's row and section print, so a
name is told from the names beside it and no further (seat SEM's receipt, item 10, row 6). -/
def displayName (among : List String) (name : String) : String := Id.run do
  let parts := name.splitOn "."
  let others := (among.eraseDups.filter (· != name)).map (·.splitOn ".")
  for count in [1:parts.length] do
    let tail := parts.drop (parts.length - count)
    unless others.any (fun other => other.drop (other.length - count) == tail) do
      return String.intercalate "." tail
  return name

/-- `displayName among` for every name of `among` at once, as a table. Each run of last components
of each distinct name is counted once, so a name's display is its shortest run that only it ends
in: the count is one. A component holds no dot, so a run is told by its spelling. The answer is
data, not a closure: a definition that returns a closure is compiled with the closure's argument
as one more parameter, and its tables would be built again at every call. -/
def displayNames (among : List String) : Std.HashMap String String :=
  let distinct := dedup among
  let runs (name : String) : List String :=
    let parts := name.splitOn "."
    (List.range parts.length).map fun k => String.intercalate "." (parts.drop k)
  let counts : Std.HashMap String Nat := distinct.foldl (init := {}) fun m name =>
    (runs name).foldl (fun m run => m.insert run (m.getD run 0 + 1)) m
  let shown : Std.HashMap String String := distinct.foldl (init := {}) fun m name =>
    -- the runs from the longest, so the last one counted once is the shortest; the whole name
    -- is no candidate, as in `displayName`
    let unique := ((runs name).drop 1).filter (counts.getD · 0 == 1)
    m.insert name (unique.getLast?.getD name)
  shown

/-- A name as `displayNames` shows it, and by `displayName` when the table lacks it. -/
def shownIn (table : Std.HashMap String String) (among : List String) (name : String) : String :=
  match table[name]? with
  | some shown => shown
  | none => displayName among name


/-! ## The document -/

private def code (n : Name) : Inline := .code n.toString

/-- Names as code, separated by commas; a dash for none. -/
private def codes (shown : String → String) (ns : List String) : Line :=
  if ns.isEmpty then [.text "—"] else
    List.intercalate [.text ", "] (ns.map fun n => [.code (shown n)])

private def claimKey (id : String) : String := "claim:" ++ id

/-- A claim's evidence in one cell: its declaration, with the goals it rests on, or the reason
that stands in for one. -/
private def evidenceCell (e : Evidence) : Line :=
  match e with
  | .modulo d => [code d.name, .text ", modulo "] ++
      List.intercalate [.text ", "] (d.restsOn.map fun g => [.code (g.getString!)])
  | .absent reason => [.text reason]
  | .assumed source _ => [.text "assumed: ", .text source]
  | e => (e.declaration?.map fun d => [code d.name]).getD []

/-- Claims by their ids, each a link; a dash for none. -/
private def claimRefs (ids : List String) : Line :=
  if ids.isEmpty then [.text "—"] else
    List.intercalate [.text ", "] (ids.map fun id => [.ref (claimKey id) id])

/-- Where a claim stands: a headline, a step with the first two claims that it serves, or beside a
headline. A claim with no theorem of its own has no place. -/
private def placeCell (c : ClaimEntry) : Line :=
  match c.claim.place with
  | .headline _ => [.text "headline"]
  | .beside h _ => .text "beside " :: claimRefs [h]
  | .step =>
    if c.serves.isEmpty then [.text "—"] else
      .text "step of " :: claimRefs (c.serves.take 2) ++
        (if c.serves.length > 2 then [.text s!" and {c.serves.length - 2} more"] else [])

/-- **The headlines**: the terms that their sentences share, then one row for each, its sentence
first. The steps are counted, since each step's own row names what it serves, and the claims beside
a headline are named. -/
private def headlinesPart (terms : List Term) (claims : List ClaimEntry) : Block :=
  let serving (h : String) (beside : Bool) := claims.filter fun c =>
    c.serves.contains h && (c.claim.place matches .beside _ _) == beside
  let rows := claims.filterMap fun c => match c.claim.place with
    | .headline sentence => some [[.text sentence], claimRefs [c.claim.id],
        [.status c.evidence.tag], [.text (toString (serving c.claim.id false).length)],
        claimRefs ((serving c.claim.id true).map (·.claim.id))]
    | _ => none
  let shared : List Block := if terms.isEmpty then [] else [
    .para [.text "The sentences share these terms. Each has one meaning, that of its Lean ",
      .text "definitions."],
    .table ["Term", "Definition", "In Lean"] (terms.map fun t =>
      [[.text t.word], [.text t.definition],
       List.intercalate [.text ", "] (t.stands.map fun n => [code n])])]
  .part "headlines" "Headlines" <| [
    .para [.text s!"{rows.length} headlines state the main results in plain words. ",
      .text "Each other claim whose witness is a theorem is a step or stands beside ",
      .text "a headline."]] ++ shared ++ [
    .para [.text "The report checks two things in the compiled proofs. ",
      .text "The proof of a headline, or of a claim beside one, uses the theorem of each step. ",
      .text "No such proof uses the theorem of a claim beside a headline. ",
      .text "A step that only claims beside a headline use is a step of those claims."],
    .para [.text "The author judges the rest: which claims are headlines, their sentences, ",
      .text "the headline that a claim stands beside, and the reason. No check compares ",
      .text "a sentence with its theorem. The claim's own part prints the exact statement."],
    .table ["Headline", "Claim", "Status", "Steps", "Beside it"] rows]

/-- A register record a claim cites, as its id, status and verbatim row. -/
private def recordBlocks (r : RegisterRow) : List Block :=
  [.para [.text "Register record ", .code r.id, .text s!" ({r.registerStatus})"], .code "text" r.record]

/-- A claim's own part: its title, what its table row leaves out (a headline's sentence with the
terms that it uses, the reason of a claim beside one, the evidence's module, an assumption's
reason, the literature), its statement and the register records it cites. -/
private def claimPart (terms : List Term) (c : ClaimEntry) : Block :=
  let e := c.evidence
  let used := match c.claim.place with
    | .headline sentence => (terms.filter (usesTerm sentence ·)).map (·.word)
    | _ => []
  let fields : List (String × Line) :=
    (match c.claim.place with
      | .headline sentence => ("Headline", [.text sentence]) ::
          (if used.isEmpty then [] else [("Terms", [.text (", ".intercalate used ++ ". "),
            .ref "headlines" "The headlines", .text " come with the definitions."])])
      | .beside h why => [("Beside", claimRefs [h] ++ [.text s!". {why}"])]
      | .step => []) ++
    (e.declaration?.map fun d => ("Module", [code d.module])).toList ++
    (match e with | .assumed _ reason => [("Reason", [.text reason])] | _ => []) ++
    c.claim.literature.map fun l =>
      ("Literature", [.text l.work, .text ", ", .text l.locator, .text s!" ({l.relation})"])
  let records := (match e with | .refuted row => [row] | _ => []) ++ c.contestedBy
  .part (claimKey c.claim.id) c.claim.id <|
    [.para [.text c.claim.title]] ++ ((e.declaration?.bind (·.doc)).map prose).getD [] ++
    (if fields.isEmpty then [] else [.fields fields]) ++
    (e.declaration?.map fun d => [Block.code "lean" d.statement]).getD [] ++
    records.flatMap recordBlocks

/-- A concept's name and its description, from a title written `Name: description`. -/
private def nameAndDescription (title : String) : String × String :=
  match title.splitOn ": " with
  | name :: rest@(_ :: _) => (name, ": ".intercalate rest)
  | _ => (title, "")

/-- How many claims stand at each status, in the order of the legend. -/
private def statusCounts (claims : List ClaimEntry) (noun : String := "claims") : Line :=
  let words := ["proved", "modulo", "goal", "refuted", "absent", "assumed"]
  let present := words.filterMap fun w =>
    let n := (claims.filter (·.evidence.tag == w)).length
    if n == 0 then none else some (n, w)
  [.text s!"{claims.length} {noun}: "] ++ List.intercalate [.text ", "]
    (present.map fun (n, w) => [.text s!"{n} ", .status w]) ++ [.text "."]

/-- A concept's part, headed by its name (its key beside it): an opening paragraph that summarises
it, its description and its claims by status, which the site's list of concepts shows; its
claims' table, with a column of contesting records only when a record contests one; then each
claim's part. -/
private def conceptPart (terms : List Term) (concept : Concept) (claims : List ClaimEntry) :
    Block :=
  let (name, description) := nameAndDescription concept.title
  let contested := claims.any (!·.contestedBy.isEmpty)
  .part ("concept:" ++ concept.id) name <|
    [.para ((if description.isEmpty then [] else [.text (description ++ ". ")]) ++ statusCounts claims),
     .table (["Claim", "Role", "Place", "Status", "Evidence"] ++
         (if contested then ["Contested by"] else []))
       (claims.map fun c =>
         [[.ref (claimKey c.claim.id) c.claim.id], [.text (roleName c.claim.role)], placeCell c,
          [.status c.evidence.tag], evidenceCell c.evidence] ++
            (if contested then [codes id (c.contestedBy.map (·.id))] else []))] ++
    claims.map (claimPart terms)

private def applicabilityPart (cuts : List CutEntry) : Block :=
  .part "applicability" "Applicability decisions"
    [.table ["Concept", "Row", "Who", "Excluded", "Reason"] (cuts.map fun c =>
      [[.ref ("concept:" ++ c.cut.concept) c.cut.concept], [.text (toString c.cut.decisionRow)],
       [.text c.who], [.text c.cut.excluded], [.text c.cut.reason]])]

private def placementPart (p : PlacementEntry) : Block :=
  let tagged := (p.declarations.filter (·.tagged)).length
  let unplaced := p.unplacedByModule.foldl (fun total row => total + row.2) 0
  .part "placement" "Placement"
    [.para [.text placementUniverse],
     .para [.text s!"Tagged: {tagged}; inherited (provisional): {p.declarations.length - tagged}; unplaced: {unplaced}."]]

/-- The names in an order where each comes before every name its edges reach, the given order kept
among the names free at once (Kahn's algorithm). A name on a cycle comes last, in the given order:
a figure ranks by this order, and an edge against it is drawn as a back edge. -/
private def topoOrder (names : List String) (succ : String → List String) : List String := Id.run do
  let mut indeg : Std.HashMap String Nat := names.foldl (fun m n => m.insert n 0) {}
  for n in names do
    for d in succ n do
      if indeg.contains d then indeg := indeg.insert d (indeg.getD d 0 + 1)
  let mut out : Array String := #[]
  let mut done : Std.HashSet String := {}
  for _ in names do
    match names.find? (fun n => !done.contains n && indeg.getD n 0 == 0) with
    | none => break
    | some n =>
      out := out.push n
      done := done.insert n
      for d in succ n do
        if indeg.contains d then indeg := indeg.insert d (indeg.getD d 0 - 1)
  return out.toList ++ names.filter (!done.contains ·)

/-- The plan section: the requirements table, the next goals, the open parts by state, the loose
goals, then one part per requirement with its open parts, two figures (decisions row 365) and the
table of the nodes it reaches. The open spine draws the requirement's planned goals and the
theorems proved modulo them; the concept map draws its reach by concept. A node of a figure opens
its goal's part of the open work or its claim (`claimOf`, a witness's name to its claim). A name
prints by `displayName`, among the names of its own row and part. -/
private def planPart (plan : PlanEntry) (concepts : List Concept) (claimOf : Std.HashMap String String) :
    Block := Id.run do
  let index : Std.HashMap String NodeEntry := plan.nodes.foldl (fun m n => m.insert n.name.toString n) {}
  let statusOf (n : String) : String := ((index[n]?).map (·.standing)).getD "missing"
  let nearestOf (n : String) : List String := ((index[n]?).map (·.nearest.map Name.toString)).getD []
  let restsOnOf (n : String) : List String := ((index[n]?).map (·.restsOn.map Name.toString)).getD []
  let str (ns : List Name) : List String := ns.map Name.toString
  -- every name that a traversal can meet: the nodes, and every name a node's edge names
  let names := dedup (plan.nodes.flatMap fun n => n.name.toString :: str n.nearest)
  -- per requirement: the nodes its top and placed nodes reach, the names still queued, and every
  -- name its row and part print, traversed once
  let sections := plan.requirements.map fun req =>
    let start := str ((req.top ++ req.placed).map (·.1))
    let (reach, pending) := reachThrough nearestOf (names.length + start.length) start
    let printed := dedup (start ++ str req.next ++ reach ++ pending ++
      reach.flatMap fun n => restsOnOf n ++ nearestOf n)
    (req, reach, pending, printed)
  let listed (shown : String → String) (ns : List (Name × String)) : Line :=
    if ns.isEmpty then [.text "—"] else
      List.intercalate [.text ", "] (ns.map fun (n, s) => [.code (shown n.toString), .text " (", .status s, .text ")"])
  let rows := sections.map fun (req, _, _, printed) =>
    let shown := shownIn (displayNames printed) printed
    [[.ref ("req:" ++ req.requirement.id) req.requirement.id], [.status (if req.proved then "proved" else "open")],
     listed shown req.top, listed shown req.placed, codes shown (str req.next)]
  let next := str plan.next
  let unplaced := str plan.unplacedGoals
  let loose := shownIn (displayNames (next ++ unplaced)) (next ++ unplaced)
  let parts := plan.requirements.flatMap (·.requirement.openParts)
  let count (state : String) : Nat := (parts.filter (·.state.word == state)).length
  let mut body : List Block := [
    .para [.text "The requirements and their nodes. A node is a planned goal (a theorem whose body is ",
      .code "sorry", .text ", declared by ", .code "proof_goal", .text ") or a theorem a requirement names. ",
      .text "Its status is derived from its proof, with goals as leaves (", .code "tools/ProofGraph/Plan.lean",
      .text ", decisions row 203). The status is goal, modulo (proved from the goals it rests on), or proved. ",
      .text "An edge goes from a node to the nodes its proof reaches first."],
    .para [.text "A requirement's nodes are its top nodes, named by the registry, and the declarations placed at it (",
      .code "@[semantics \"concept\" (requirement := Rn)]",
      .text ", decisions row 207). A requirement is proved when every node is proved and no open part remains. ",
      .text "An open part is one not yet stated as a goal."],
    .table ["Requirement", "Status", "Top nodes", "Placed nodes", "Next goals"] rows,
    .para ([.text s!"Next goals ({next.length}): "] ++ codes loose next),
    .para [.text s!"Open parts, with no planned goal ({parts.length}), by state:"],
     .fields [("Not triaged", [.text (toString (count "untriaged"))]),
       ("Worded as a proposed claim", [.text (toString (count "proposed"))]),
       ("Waits on a ruling", [.text (toString (count "ruling"))]),
       ("Needs a definition", [.text (toString (count "definition"))]),
       ("After other work", [.text (toString (count "work"))])]]
  unless unplaced.isEmpty do
    body := body ++ [.para ([.text s!"Goals no requirement reaches ({unplaced.length}): "] ++ codes loose unplaced)]
  for (req, reach, pending, printed) in sections do
    let shown := shownIn (displayNames printed) printed
    let reached := Std.HashSet.ofList reach
    let incomplete : List Line := if pending.isEmpty then [] else
      [[.text s!"Incomplete: the traversal stopped with {pending.length} names not visited ("] ++ codes shown pending ++ [.text ")."]]
    let openLines : List Line := req.requirement.openParts.map fun part =>
      let label := match part.state.word with
        | "proposed" => "Open, worded as a proposed claim"
        | "ruling" => s!"Open, waits on a ruling ({part.state.on})"
        | "definition" => s!"Open, needs a definition ({part.state.on})"
        | "work" => s!"Open, after other work ({part.state.on})"
        | _ => "Open, not triaged"
      [.text (label ++ ": " ++ part.text)]
    let id := req.requirement.id
    -- the open spine (decisions row 365): the goals and the theorems proved modulo them that the
    -- requirement reaches, each before the nodes its proof reaches first; a goal opens its part of
    -- the open work, a claim's witness its claim
    let isOpen (n : String) : Bool := statusOf n == "goal" || statusOf n == "modulo"
    let opens := topoOrder (reach.filter isOpen) fun n => (nearestOf n).filter isOpen
    let spine : List Block := if opens.isEmpty then [] else
      [.graph ("fig:open:" ++ id)
        s!"The open part of {id}: its planned goals and the theorems proved modulo them. An arrow goes from a node to a node its proof reaches first."
        (opens.map fun n => {
          key := n, label := shown n, status := statusOf n
          ref := if ((index[n]?).map (·.goal)).getD false then some ("open:" ++ n)
            else (claimOf[n]?).map claimKey })
        (opens.flatMap fun n => ((nearestOf n).filter isOpen).map (n, ·))]
    -- the concept map: the reach by the concept each node is placed at, by its tag or its module
    let conceptOf (n : String) : String :=
      match (index[n]?).bind (·.placement) with
      | some p => p.concept
      | none => (((index[n]?).bind fun e => concepts.find? (·.defaultModules.contains e.module)).map (·.id)).getD ""
    let conceptEdges := (reach.flatMap fun n => (nearestOf n).filterMap fun d =>
      if reached.contains d && conceptOf n != conceptOf d then some (conceptOf n, conceptOf d) else none).eraseDups
    -- each concept before the concepts its nodes' proofs reach, so the fewest arrows run back
    let cs := topoOrder (dedup (reach.map conceptOf)) fun c => conceptEdges.filterMap fun (a, b) =>
      if a == c then some b else none
    let conceptMap : List Block := if cs.length < 2 then [] else
      [.graph ("fig:concepts:" ++ id)
        s!"{id} by concept: each concept its nodes are placed at, by tag or by module. An arrow goes where a node's proof reaches a node of another concept."
        (cs.map fun c =>
          let members := reach.filter (conceptOf · == c)
          let opened := (members.filter isOpen).length
          { key := if c.isEmpty then "none" else c
            label := if c.isEmpty then "No concept" else (nameAndDescription (((concepts.find? (·.id == c)).map (·.title)).getD c)).1
            status := if opened == 0 then "proved" else "open"
            detail := s!"{members.length} nodes" ++ (if opened == 0 then "" else s!", {opened} open")
            ref := if c.isEmpty then none else some ("concept:" ++ c) })
        (conceptEdges.map fun (a, b) => (if a.isEmpty then "none" else a, if b.isEmpty then "none" else b))]
    let nodeRows := (reach.filter (index.contains ·)).map fun n =>
      [[.code (shown n)], [.status (statusOf n)], codes shown (restsOnOf n), codes shown (nearestOf n)]
    let lines := incomplete ++ openLines
    body := body ++ [.part ("req:" ++ id) (id ++ ": " ++ req.requirement.title) <|
      (if lines.isEmpty then [] else [.items lines]) ++ spine ++ conceptMap ++
      [.table ["Node", "Status", "Rests on", "Nearest nodes"] nodeRows]]
  return .part "plan" "Plan" body

/-- The shortest chain from `start` to `goal` along `nearestOf`, through the nodes `inside` keeps,
breadth first; `none` when the bound runs out first or no chain exists. -/
private def chainTo (nearestOf : String → List String) (inside : String → Bool) (bound : Nat)
    (start goal : String) : Option (List String) := Id.run do
  let mut parent : Std.HashMap String String := {}
  let mut queue : Array String := #[start]
  let mut head := 0
  let mut seen : Std.HashSet String := Std.HashSet.emptyWithCapacity.insert start
  for _ in [0:bound] do
    let some n := queue[head]? | break
    head := head + 1
    for d in nearestOf n do
      if inside d && !seen.contains d then
        seen := seen.insert d
        parent := parent.insert d n
        queue := queue.push d
  unless seen.contains goal do return none
  let mut path := [goal]
  let mut at' := goal
  for _ in [0:bound] do
    match parent[at']? with
    | some p => path := p :: path; at' := p
    | none => break
  return some path

/-- **The open work** (the understanding note's slice OPEN): each planned goal of the plan with its
docstring, which says why its proof waits, its statement, the claims and requirements that rest on
it, and the chain by which each theorem proved modulo it reaches it. Every name and edge is the
report's. -/
private def openPart (plan : PlanEntry) (claims : List ClaimEntry) : Block := Id.run do
  let index : Std.HashMap String NodeEntry := plan.nodes.foldl (fun m n => m.insert n.name.toString n) {}
  let goals := plan.nodes.filter (·.goal)
  let modulo := plan.nodes.filter (·.standing == "modulo")
  let open' := (goals ++ modulo).map (·.name.toString)
  let openSet := Std.HashSet.ofList open'
  let shown := shownIn (displayNames open') open'
  let nearestOf (n : String) : List String := ((index[n]?).map (·.nearest.map Name.toString)).getD []
  let restsOn (n : String) (g : String) : Bool := ((index[n]?).map (·.restsOn.any (·.toString == g))).getD false
  let refs (ls : List Line) : Line := if ls.isEmpty then [.text "—"] else List.intercalate [.text ", "] ls
  let mut parts : List Block := []
  for g in goals do
    let name := g.name.toString
    let claimRefs := claims.filterMap fun c => match c.evidence with
      | .goal d | .modulo d =>
        if d.name.toString == name || d.restsOn.any (·.toString == name) then some [.ref (claimKey c.claim.id) c.claim.id] else none
      | _ => none
    let reqRefs := plan.requirements.filterMap fun r =>
      if (r.top ++ r.placed).any (fun (n, _) => n.toString == name || restsOn n.toString name) then
        some [.ref ("req:" ++ r.requirement.id) r.requirement.id]
      else none
    let chains : List Line := modulo.filterMap fun m =>
      if !m.restsOn.any (·.toString == name) then none else
      (chainTo nearestOf openSet.contains open'.length m.name.toString name).map fun path =>
        List.intercalate [.text " → "] (path.map fun n => [.code (shown n)])
    parts := parts ++ [.part ("open:" ++ name) (shown name) <|
      (match g.doc with
        | some d => prose d
        | none => [.para [.text "No docstring says why this goal waits."]]) ++
      [.fields [("Module", [.code g.module.toString]), ("Claims", refs claimRefs), ("Requirements", refs reqRefs)],
       .code "lean" g.statement] ++
      (if chains.isEmpty then [] else
        [.para [.text s!"Proved modulo this goal ({chains.length}), each by its shortest chain of nearest nodes:"],
         .items chains])]
  return .part "open" "Open work" <|
    [.para [.text s!"The open part of the plan: {goals.length} planned goals, and {modulo.length} theorems proved modulo them. ",
      .text "A goal's docstring, written with its statement, says why its proof waits. A chain shows how a theorem ",
      .text "reaches a goal. Each step is an edge of the plan, from a node to a node its proof reaches first."]] ++ parts

/-- The acceptance section (decisions row 206): one row per program, its stage as its battery
declares it, and the programs each requirement keeps waiting. -/
private def acceptancePart (programs : List AcceptanceEntry) : List Block :=
  if programs.isEmpty then [] else
  let short (p : AcceptanceEntry) : String := p.program.getString!
  let yes (b : Bool) : Line := [.text (if b then "yes" else "no")]
  let ids := dedup (programs.flatMap (·.waitsOn))
  let ordered := ids.toArray.qsort fun a b => (a.drop 1).toNat! < (b.drop 1).toNat!
  [.part "acceptance" "Acceptance programs" [
    .para [.text "The rc.112 probe programs as acceptance tests (decisions row 206; ", .code "Test/Dogfood/README.md",
      .text "). Each row is the ", .code "stage", .text " its battery declares, which a guard ties to the battery's own measurement, and the requirements it ",
      .code "waitsOn", .text ". A slice that moves a program edits both."],
    .table ["Program", "Admitted", "Answer", "Printed", "Read back", "Refused parts", "Waits on"] (programs.map fun p =>
      [[.code (short p)], yes p.stage.admitted, [.text p.stage.answer], yes p.stage.printed, yes p.stage.readBack,
       (if p.stage.refused.isEmpty then [.text "—"] else
         [.text ("; ".intercalate (p.stage.refused.map fun (part, verdict) => s!"{part} ({verdict})"))]),
       List.intercalate [.text ", "] (p.waitsOn.map fun r => [.ref ("req:" ++ r) r])]),
    .para [.text "The programs each requirement keeps waiting:"],
    .items (ordered.toList.map fun id =>
      [.ref ("req:" ++ id) id, .text ": "] ++
        List.intercalate [.text ", "] ((programs.filter (·.waitsOn.contains id)).map fun p => [.code (short p)]))]]

/-- The report as one document. Concepts group their claims once, in the registry's order. -/
def Report.document (r : Report) : Document :=
  let byConcept : Std.HashMap String (Array ClaimEntry) :=
    r.claims.foldl (fun m c => m.insert c.claim.concept ((m.getD c.claim.concept #[]).push c)) {}
  { title := "Semantics evidence"
    producer := [producer, "format: effect4-semantics-report v10", s!"command: {command}",
      s!"inputs: {", ".intercalate inputs}"]
    body :=
      [.para ([.text "Effect4 makes "] ++ statusCounts r.claims "claims about Effect's runtime"),
       .para [.text "A claim's evidence comes from its Lean declaration and is never written by hand (decisions row 203). ",
        .ref "open" "The open work", .text " lists the planned goals that the remaining claims rest on, and why each waits."],
       .para [.text "Every witness uses no axiom beyond ", .code "propext", .text " and ", .code "Quot.sound",
        .text ", or the page is not written. That ceiling covers the evidence shown here, not the whole library. ",
        .text "A claim's English is written by hand. A placement that a declaration inherits from its module is provisional."],
       .para [.text "A register record links a claim to a historical attack. Read the whole row: an early status word ",
        .text "may stand beside a later repair."],
       .part "statuses" "How to read a status" [
         .items [
           [.status "proved", .text ": a theorem whose proof rests on no planned goal."],
           [.status "modulo", .text ": a theorem proved from planned goals; it names the goals it rests on."],
           [.status "goal", .text ": a planned goal (", .code "proof_goal", .text "), a statement whose proof is still ",
            .code "sorry", .text "; a claim whose statement is one."],
           [.status "open", .text ": a requirement with a node not yet proved, or a part not yet stated as a goal."],
           [.status "refuted", .text ": a register record refutes the claim with a theorem."],
           [.status "absent", .text ": no declaration states the claim yet; its row gives the reason."],
           [.status "assumed", .text ": the claim is taken from an outside source, with its reason."],
           [.status "missing", .text ": in the plan, a name that no node holds."]]],
       headlinesPart r.terms r.claims, openPart r.plan r.claims] ++
      r.concepts.map (fun c => conceptPart r.terms c (byConcept.getD c.id #[]).toList) ++
      [applicabilityPart r.cuts, placementPart r.placement,
       planPart r.plan r.concepts (r.claims.foldl (init := {}) fun m c =>
         match c.evidence.declaration? with
         | some d => m.insert d.name.toString c.claim.id
         | none => m)] ++ acceptancePart r.acceptance }

end Tools.Semantics
