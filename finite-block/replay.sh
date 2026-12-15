#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
BUILD_ROOT=${BUILD_ROOT:-"$PWD/.replay-oleans"}
mkdir -p "$BUILD_ROOT"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$1:$LEAN_PATH"
  while IFS= read -r module; do
    path=${module//./\/}
    mkdir -p "$(dirname "$1/$path")"
    printf "\\n## %s\\n" "$module"
    lean -o "$1/$path.olean" "$path.lean"
  done < BUILD_ORDER.txt
' bash "$BUILD_ROOT"
