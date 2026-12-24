#!/bin/bash
# Build a pushed commit for Linux on x86-64 in a container, and put it into the build cache (row 458).
# `tools/cache/put.sh` calls this on a machine that is not one. Docker must run, with 4 GB free.
set -eu
docker run --rm -i --platform linux/amd64 --memory 4200m --memory-swap 5200m \
  -e BUILD_CACHE_KEY -e LEAN_NUM_THREADS=4 -e REV="$1" ubuntu:24.04 bash -eu <<'IN'
export DEBIAN_FRONTEND=noninteractive
apt-get update -qq
apt-get install -y -qq git curl ca-certificates make python3 > /dev/null 2>&1
git init -q /root/effect4
git -C /root/effect4 remote add origin https://github.com/pure-algebra/lean4-effect4
git -C /root/effect4 fetch -q --depth 100 origin "$REV:refs/remotes/origin/built"
git -C /root/effect4 switch -q --detach origin/built
cd /root/effect4
sh tools/cache/session.sh
tools/cache/put.sh
IN
