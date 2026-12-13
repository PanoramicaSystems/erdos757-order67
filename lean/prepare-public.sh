#!/usr/bin/env bash
# Pan Arabica Systems research. Optional setup of public dependencies.
# Usage: bash prepare-public.sh NEW_DIRECTORY
# All networked operations use the public Ouahchi project in a fresh directory.
set -euo pipefail
umask 077
if [[ $# -ne 1 ]]; then
  printf 'Supply a new directory for the public toolchain and caches.\n' >&2
  exit 2
fi
mkdir "$1"
cd "$1"
base=$PWD
date -u
printf 'Public work directory: %s\n' "$base"
upstream=c7e4f6785ac09c1636f9aaa63546f5990e16d8a7
curl -fsSL --retry 2 \
  "https://codeload.github.com/aminouahchiao-lab/erdos757-eight-fifteenths/zip/$upstream" \
  -o public-source.zip
unzip -q public-source.zip
mv "erdos757-eight-fifteenths-$upstream" project
echo '9f2ce82c3c28211e31692267b3abd3a8b8437265aa1e2dad52cd252d68b468ec  project/Solution.lean' | sha256sum -c -
echo 'f33f020a531ca098f603693025b730b63c750f318839c2e42dc4b2acfa03e526  project/lake-manifest.json' | sha256sum -c -
cp project/lake-manifest.json before.json

# Linux x86-64 bundle. On a different platform use the corresponding
# 4.37.0-rc2 release and adjust this step.
curl -fsSL --retry 2 \
  https://github.com/leanprover/lean4/releases/download/v4.37.0-rc2/lean-4.37.0-rc2-linux.tar.zst \
  -o lean.zst
echo '21f6c1950765a2fcfd34d9925904fe0032f85ca0601df147037b38b3fe0a1ce6  lean.zst' | sha256sum -c -
tar --zstd -xf lean.zst
bin="$base/lean-4.37.0-rc2-linux/bin"
export PATH="$bin:$PATH"
export LEAN_NUM_THREADS=1
lean --version
cd project
lake update
python3 - <<'PY'
import json
from pathlib import Path
if json.loads(Path("../before.json").read_text()) != json.loads(Path("lake-manifest.json").read_text()):
    raise RuntimeError("Public dependencies differ from the pinned manifest")
PY
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
printf 'For the replay use --lean-bin %q --packages %q\n' "$bin" "$PWD/.lake/packages"
date -u
