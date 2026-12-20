#!/usr/bin/env bash
# From Lean/, after the main build. Pass an output directory outside Lean/.
set -euo pipefail
scope=${1:?use closed or parametric}
out=${2:?output directory}
action=${3:-all}
here="$(cd "$(dirname "$0")" && pwd)"
export LEAN_PATH="$PWD/.lake/build/lib/lean:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1
mkdir -p "$out"
case "$scope" in
  closed)
    mod=ExactClient
    names=(PrivateReview757.exact_claim)
    deps=(Descent.complete_exclusion Descent.earlier_reduction Descent.Forward.reduction
          Descent.exclusion_if_reduced Descent.conditional_exclusion Descent.from_ready
          Liu757.transversal_bound Liu757.propositionFour)
    ;;
  parametric)
    mod=ReductionProof
    names=(Descent.Forward.reduction Descent.conditional_exclusion)
    deps=(Descent.from_ready)
    ;;
  *) echo "unknown scope" >&2; exit 2 ;;
esac
file="$out/$scope.export"
function checked() {
    local rc=0
    echo "$(date -u +%FT%TZ) + $*" >&2
    time "$@" || rc=$?
    echo "$(date -u +%FT%TZ) exit $rc" >&2
    return "$rc"
}
function make_export() {
    checked leanexport "$mod" -- "${names[@]}" > "$file"
    checked python3 -I -B "$here/audit_export.py" "$file" "${names[@]}" "${deps[@]}"
}
function kernel() { checked leanchecker --from-export "$file"; }
function nanoda() { checked nanoda_bin "$here/$scope.json" < "$file"; }
function secondary() { checked lean4lean --import "$file"; }
case "$action" in
  export) make_export ;;
  kernel) kernel ;;
  nanoda) nanoda ;;
  lean4lean) secondary ;;
  all) make_export; kernel; nanoda; secondary ;;
  *) echo "use export, kernel, nanoda, lean4lean or all" >&2; exit 2 ;;
esac
