#!/bin/bash
# Put the build of this commit into the build cache (row 458), where a cloud session finds it.
#
# Cloud sessions are Linux on x86-64, and Lake keeps each platform's builds apart. So this builds and
# sends on such a machine, and on any other it runs itself in a container (tools/cache/linux.sh).
# The upload key is BUILD_CACHE_KEY, or the file ~/.config/effect4/build-cache-key.
set -eu
cd "$(dirname "$0")/../.."
PATH="$HOME/.elan/bin:$PATH"
cache=https://effect4-build-cache.kokokessy.workers.dev repo=pure-algebra/lean4-effect4
export BUILD_CACHE_KEY=${BUILD_CACHE_KEY:-$(cat "$HOME/.config/effect4/build-cache-key")}
rev=$(git rev-parse HEAD)
git diff --quiet HEAD || { echo "Commit first: a build is filed under its commit."; exit 1; }
[ -n "$(git branch -r --contains "$rev")" ] || { echo "Push first: a cloud session asks for a commit it has."; exit 1; }
[ "$(uname -sm)" = "Linux x86_64" ] || exec tools/cache/linux.sh "$rev"

outputs=.lake/outputs.jsonl
lake build Effect4 Effect4Laws -o "$outputs"
built=$(lake env printenv LAKE_CACHE_DIR)/artifacts
index=r/$repo/pt/x86_64-unknown-linux-gnu/tc/$(sed 's|/|--|; s|:|---|' lean-toolchain)/$rev.jsonl

# curl reads the key and the names from its input, so that no other process sees the key.
send() {
  { printf 'header = "Authorization: Bearer %s"\n' "$BUILD_CACHE_KEY"; cat; } |
    curl -sS --fail --retry 4 --parallel --parallel-max 24 --config -
}
file() { printf 'upload-file = "%s"\nurl = "%s/%s"\noutput = "/dev/null"\n' "$1" "$cache" "$2"; }

grep -oE '[0-9a-f]{16}[.][a-z.]+' "$outputs" | sort -u | while read -r name; do
  file "$built/$name" "a/$repo/${name%%.*}.art"
done | send
file "$outputs" "$index" | send # last: a session that finds the index finds its files
curl -sSf "$cache/$index" | cmp -s - "$outputs" || { echo "The index did not arrive whole."; exit 1; }
echo "Done: $(($(grep -c . "$outputs") - 1)) files. A cloud session at ${rev:0:9} or later gets this build."
