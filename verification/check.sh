#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-}" in
  lean|finite-block) project="$1" ;;
  *) echo 'Usage: bash verification/check.sh lean|finite-block' >&2; exit 2 ;;
esac
python3 verification/check.py --sources
logs="$PWD/build-logs/$project"
mkdir -p "$logs"
cd "$project"
lean --version | tee "$logs/lean.txt"
grep -F 'version 4.19.0' "$logs/lean.txt" | grep -F '6caaee842e94'
lake exe cache get 2>&1 | tee "$logs/cache.txt"
lake env python3 -u ../verification/check.py 2>&1 | tee "$logs/compile.txt"
python3 ../verification/check.py --sources
