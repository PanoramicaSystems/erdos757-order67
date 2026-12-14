#!/usr/bin/env bash
# Recreate the order-78 project in an empty working directory.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
here="$PWD"
mode=${1:-quick}
case "$mode" in quick|lean) ;; *) echo "Use bash order78/verify.sh quick or lean" >&2; exit 2;; esac
sha256sum --quiet -c SHA256SUMS
(cd ../lean && sha256sum --quiet -c SOURCE.SHA256)
python3 -B example.py | cmp - example.json
if [[ "$mode" == quick ]]; then
    dir=$(mktemp -d)
    trap 'rm -rf -- "$dir"' EXIT
else
    dir=${ORDER78_DIR:-"$PWD/../build-order78"}
    mkdir "$dir"
    dir=$(cd "$dir" && pwd)
fi
# Only copy the 429 named inputs, always ignoring existing build outputs.
python3 -B - "$dir" <<'PY'
from pathlib import Path
import hashlib,sys,shutil
d=Path(sys.argv[1])
seen=set()
for line in Path('PROJECT.sha256').read_text().splitlines():
    digest,name=line.split('  ',1)
    if name in seen or Path(name).name!=name:
        raise SystemExit('Bad manifest entry')
    seen.add(name)
    src=Path('overlay')/name
    if not src.exists():
        src=Path('../lean')/name
    if hashlib.sha256(src.read_bytes()).hexdigest()!=digest:
        raise SystemExit('Bad digest for '+name)
    shutil.copyfile(src,d/name)
if len(seen)!=429:
    raise SystemExit('Incorrect input count')
print('Upper example and all 429 input files checked.')
PY
if [[ "$mode" == quick ]]; then exit 0; fi
bin=${LEAN_BIN:-"$here/../.public-tools/lean-4.37.0-rc2-linux/bin"}
packages=${LEAN_PACKAGES:-"$here/../.public-tools/project/.lake/packages"}
test -x "$bin/lean" && test -d "$packages/mathlib" || { echo 'Prepare dependencies as in README.md first.' >&2; exit 1; }
export PATH="$(cd "$bin" && pwd):$PATH"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2} NO_COLOR=1 LEAN_ABORT_ON_PANIC=1
mkdir "$dir/.lake"
cp -a --reflink=auto "$packages" "$dir/.lake/packages"
cd "$dir"
if [[ $(ulimit -Ss) != unlimited ]] && (( $(ulimit -Ss) < 65536 )); then ulimit -Ss 65536; fi
lean --version | tee version.txt
grep -q '97c12b4b3a30da846df0acb6ea9bedffa21428ea' version.txt
python3 -B - <<'PY'
import json,subprocess
for p in json.load(open('lake-manifest.json'))['packages']:
    path='.lake/packages/'+p['name']
    if subprocess.check_output(['git','-C',path,'rev-parse','HEAD'],text=True).strip()!=p['rev']:
        raise SystemExit('Wrong revision for '+path)
    subprocess.run(['git','-C',path,'diff','--quiet','HEAD','--'],check=True)
PY
lake build Bridge757
lake env lean AuditBridge.lean
lake build Close22
lake env lean Probe.lean
lake build Charge ChainUpper
lake build Statement67
lake env lean "$here/Transfer78.lean" > fresh-audit.txt
cat fresh-audit.txt
sha256sum --quiet -c "$here/PROJECT.sha256"
diff -u "$here/audit.txt" fresh-audit.txt
echo 'Order-78 elaboration and audit match.'
