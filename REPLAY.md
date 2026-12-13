# Reproduce the order-67 proof

Run the commands below at the repository root on Linux x86-64, using Bash, Python 3.10 or later with assertions enabled, and GNU core utilities.

## Check the example offline

```bash
bash VERIFY.sh quick
```

This checks the file digests in `lean/SOURCE.SHA256`, reads both import graphs and verifies the [integer example](data/upper67.json). It enumerates all 766,480 four-element subsets, reconstructs 64 arithmetic progressions, computes minimum cover size 29 and checks all 741 unordered sums on the indicated 38 points. This establishes the upper example only. [Setup](proof/Setup.md) gives a hand argument.

## Prepare public dependencies

The supplied installer uses Git, curl, unzip, tar and zstd. Allow at least 20 GB of free space. It reads public sources, checks the toolchain tarball and the upstream source and dependency manifest, then installs the Mathlib cache. Use a new directory for this step.

```bash
export MATHLIB_CACHE_DIR="$PWD/.mathlib-cache"
bash lean/prepare-public.sh .public-tools
```

For an existing installation, skip that step and set `LEAN_BIN` to the toolchain’s bin directory and `LEAN_PACKAGES` to the directory containing the prepared Mathlib and dependency checkouts, normally `.lake/packages`. Use Lean 4.37.0-rc2 (commit `97c12b4b3a30da846df0acb6ea9bedffa21428ea`), Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc` and the revisions in [lake-manifest.json](lean/lake-manifest.json).

## Rebuild the proof

Choose a single command. No network is needed after setup. For each additional run choose a fresh output directory by setting `REPLAY_DIR`. The default is `replay-output`.

| Command | What it checks |
|---|---|
| `bash VERIFY.sh number` | Rebuild all 414 modules and audit the literal equality `Check67.value : Check67.f67 = 38`. |
| `bash VERIFY.sh statement` | Rebuild the 413 modules through `Statement67` and audit five declarations, including the direct lower and upper statements of `PA757.Review.sharp67`. |
| `bash VERIFY.sh both all` | Rebuild each formulation in its own clean directory, export the two proof closures, and run all six checkers on each. Allow several hours. |

Without `all`, the script performs ordinary Lean elaboration and an axiom audit. Each run prints the definitions, theorem statements and axiom dependencies. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The script compares the reports with [the statement audit](evidence/Statement-audit.txt) and [the numerical audit](evidence/Minimax-audit.txt) as applicable. Check the output and exit status. The two formats express the same proof. The numerical theorem imports the direct one.

The optional export checkers are leanchecker, nanoda_bin, leanchecker-paranoid, lean4lean, con-ron and con-leche. The [verification record](evidence/checkers.json) summarizes the original runs, including the original transcript hashes, executable hashes and proof-export hashes. The original numerical check reused built imports. This wrapper rebuilds them afresh. Of the 414 Lean modules, 413 are byte-identical to the sources used in the recorded checks. Only a comment on line 5 of `Order67.lean` was revised for release, preserving its byte length. Some historical source headers describe the development copies as private. All required proof sources are included here.

## Further checks

```bash
python3 -B scripts/upper.py
python3 -B scripts/verify20.py
python3 -B scripts/five.py
```

The first script reconstructs the example. The second checks 192 final representatives, 141,809 minimum covers and 4,676,110 triples of requests. It checks forbidden configurations for all 54 unserved triples. The third checks the exceptional five-mark case in [Local §3](proof/Local.md). An independent C++17 check of that case is in `scripts/five_check.cpp`. The optional negative control in `evidence/Missing.lean` removes a witness from a certificate. None of these checks is a premise of the Lean proof.

See [the Lean proof guide](proof/Kernel.md) for the finite coverage arguments and [the sources and versions](lean/PROVENANCE.md) for dependency credits.
