#!/usr/bin/env bash
# Source reconstruction, proof build and optional export. See LEAN.md.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
cd "$root"
mode=${1:-all}
case "$mode" in
    all|sources|export) ;;
    *) echo 'Usage: bash verify.sh [all|sources|export]' >&2; exit 2 ;;
esac
if (( $# > 1 )); then echo 'Use the environment variables in LEAN.md.' >&2; exit 2; fi
if [[ -n ${LIU_ZIP:-} ]]; then
    python3 -I -B restore.py --zip "$LIU_ZIP"
elif [[ ! -f Lean/Attach.lean || ! -f corollary/Eight.lean || ! -f Lean/OPL/LICENSE ]]; then
    python3 -I -B restore.py
fi
python3 -I -B - <<'PY'
from hashlib import sha256
from pathlib import Path
manifest = Path("Verification/sources.sha256").read_text(encoding="utf-8").splitlines()
seen = set()
for row in manifest:
    digest, name = row.split("  ", 1)
    path = Path(name)
    if path in seen or not path.is_file() or sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit("Duplicate, missing or changed input: " + name)
    seen.add(path)
if len(seen) != 534 or sum(p.suffix == ".lean" for p in seen) != 506:
    raise SystemExit("Incomplete input list")
print("Verified 534 inputs including 502 Lean modules and 4 control sources.")
PY
if [[ "$mode" == sources ]]; then exit 0; fi

unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
cd Lean
# Use the pinned compiler even when the drivers change their working directory.
prefix="$(lean --print-prefix)"
export PATH="$prefix/bin:$PATH"
if [[ ! -x "$prefix/bin/leanchecker" ]]; then
    echo 'Install the full pinned Lean toolchain including leanchecker.' >&2
    exit 1
fi
if [[ -n ${PACKAGES:-} ]]; then
    if [[ "$PACKAGES" != /* ]]; then echo 'Use an absolute PACKAGES path.' >&2; exit 2; fi
else
    PACKAGES="$PWD/.lake/packages"
    if [[ "$mode" == all ]]; then
        read -r -a imports < ../Verification/mathlib-imports.txt
        lake exe cache get "${imports[@]}"
    fi
fi
if [[ "$mode" == export ]]; then
    python3 -I -B - "$PACKAGES" <<'PY'
import os, runpy, subprocess, sys
from pathlib import Path
support = runpy.run_path("check.py")
support["check_environment"](Path(sys.argv[1]))
support["check_sources"]()
if not support["obj"]("ExactClient").is_file():
    raise SystemExit("Build with bash verify.sh first")
subprocess.run(["bash","../Verification/replay.sh","closed","../generated","export"],check=True)
PY
    exit 0
fi
jobs=${JOBS:-2}
if ! [[ "$jobs" =~ ^[1-9][0-9]*$ ]]; then echo 'JOBS must be positive.' >&2; exit 2; fi
python3 -I -B check.py --packages "$PACKAGES" --jobs "$jobs"
python3 -I -B ../Verification/extra.py --packages "$PACKAGES"
python3 -I -B ../Verification/literal.py --packages "$PACKAGES"
python3 -I -B ../Verification/isolated.py --packages "$PACKAGES"
echo "PASS all 502 modules and isolated controls"
