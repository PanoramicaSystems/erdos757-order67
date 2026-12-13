#!/usr/bin/env bash
# Rebuild and audit one or both order-67 formulations. Tools are installed separately.
set -euo pipefail
cd "$(dirname "$0")"
umask 077
export PYTHONDONTWRITEBYTECODE=1
mode=${1:-both}
kernels=${2:-none}
case "$mode" in
  quick|statement|number|both) ;;
  *) printf '%s\n' 'Use bash VERIFY.sh [quick|statement|number|both] [none|all]' >&2; exit 2 ;;
esac
(cd lean && sha256sum --quiet -c SOURCE.SHA256)
python3 -B - <<'PY'
import sys
sys.path.insert(0, 'lean')
import replay
files = replay.verify_sources()
s = replay.modules('Statement67')
n = replay.modules('Minimax67')
if len(s) != 413 or n != s + ['Minimax67'] or {m+'.lean' for m in n} != {p for p in files if p.endswith('.lean')}:
    raise RuntimeError('Unexpected Lean import closure')
print('Checked import lists for Statement67 and Minimax67.')
PY
python3 -B scripts/upper_check.py data/upper67.json
if [[ "$mode" == quick ]]; then exit 0; fi
if [[ $(ulimit -Ss) != unlimited ]] && (( $(ulimit -Ss) < 65536 )); then ulimit -Ss 65536; fi
bin=${LEAN_BIN:-"$PWD/.public-tools/lean-4.37.0-rc2-linux/bin"}
packages=${LEAN_PACKAGES:-"$PWD/.public-tools/project/.lake/packages"}
if [[ ! -x "$bin/lean" || ! -d "$packages" ]]; then
  printf '%s\n' 'Prepare the pinned dependencies first. See REPLAY.md.' >&2
  exit 1
fi
out=${REPLAY_DIR:-"$PWD/replay-output"}
mkdir "$out"
common=(--lean-bin "$bin" --packages "$packages" --kernels "$kernels")
if [[ "$mode" == statement || "$mode" == both ]]; then
  python3 -B -u lean/replay.py "${common[@]}" --entry Statement67 --audit lean/targets.txt \
    --definitions lean/definitions.txt --out "$out/statement"
  diff -u evidence/Statement-audit.txt "$out/statement/audit.txt"
fi
if [[ "$mode" == number || "$mode" == both ]]; then
  python3 -B -u lean/replay.py "${common[@]}" --entry Minimax67 --audit lean/theorems.txt \
    --definitions lean/minimax-defs.txt --out "$out/number"
  diff -u evidence/Minimax-audit.txt "$out/number/audit.txt"
fi
printf 'Completed %s with export checkers set to %s.\n' "$mode" "$kernels"
