#!/bin/sh
# The start of a cloud session: Lean, then the newest build that was put of its history.
#
# The SessionStart hook runs this in a cloud session only. It ends well whatever happens, so that the
# session starts: with no cache, the first `lake build` compiles what it needs.
#
# The cloud environment must allow two domains besides its defaults: *.lean-lang.org, from which elan
# takes Lean, and effect4-build-cache.kokokessy.workers.dev, which holds the builds.
cd "$(dirname "$0")/../.." || exit 0
PATH="$HOME/.elan/bin:$PATH"
command -v lake > /dev/null ||
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh |
    sh -s -- -y --default-toolchain none
[ -z "${CLAUDE_ENV_FILE:-}" ] || echo 'export PATH="$HOME/.elan/bin:$PATH"' >> "$CLAUDE_ENV_FILE"
if ! lake --version; then
  echo "Lean did not install. The environment must allow *.lean-lang.org."
elif mkdir -p .lake && make --no-print-directory cache-get > .lake/cache-get.log 2>&1; then
  echo "The newest build is in Lake's cache: \`make build\` unpacks it."
else
  echo "The build cache gave nothing, so the first build compiles (.lake/cache-get.log)."
fi
exit 0
