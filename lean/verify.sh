#!/usr/bin/env bash
# Run from anywhere. Only the optional replay creates a temporary export.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lake build
lake env lean Audit.lean
if (( $# == 0 )); then exit 0; fi
mapfile -t targets < verification/targets.txt
for option in "$@"; do
  case "$option" in
    --external)
      lake env leanexport OrdinaryLieb -- "${targets[@]}" |
        lake env nanoda_bin verification/nanoda.json
      ;;
    --replay)
      file=$(mktemp "${TMPDIR:-/tmp}/ordinary-lieb.XXXXXXXX")
      trap 'rm -f -- "$file"' EXIT
      lake env leanexport OrdinaryLieb -- "${targets[@]}" > "$file"
      lake env leanchecker --from-export "$file"
      rm -f -- "$file"
      trap - EXIT
      ;;
    --modules)
      LEAN_NUM_THREADS=1 lake env leanchecker -v OrdinaryLieb
      ;;
    *)
      printf '%s\n' 'Usage  bash verify.sh [--external] [--replay] [--modules]' >&2
      exit 2
      ;;
  esac
done
