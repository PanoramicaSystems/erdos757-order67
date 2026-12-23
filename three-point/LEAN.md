# Reproducing the Lean formalization

Use a fresh working copy on Linux with Bash, Git, Python 3.10 or later, and [Elan](https://github.com/leanprover/elan) or the full pinned Lean distribution. The project uses Lean 4.37.0-rc2 at `97c12b4b3a30da846df0acb6ea9bedffa21428ea` and Mathlib at `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All nine package revisions appear in [the Lake manifest](Lean/lake-manifest.json). Start in the directory containing this file.

## Rebuild and replay

```bash
bash verify.sh
```

The first run needs network access to restore the upstream source, obtain the toolchain, fetch the pinned Git dependencies and retrieve the Mathlib cache for the 24 direct imports. The driver invokes the checker in the pinned distribution. It checks all 502 modules in three groups. Successful completion ends with `PASS all 502 modules and isolated controls`. A bare `lake build` targets only the earlier conditional proof.

Use `JOBS=1 bash verify.sh` in a fresh working copy to limit peak memory. The default is two simultaneous compilations, each using one Lean thread. The two imported finite reductions in `Table` and `CubicTable` and the kernel replay can take a long time without printing output. The imported sources have linter and deprecation warnings. New modules use `-DwarningAsError=true`.

### Independent replay on 22 December 2026

Rustam Salavatov independently replayed [commit `bf086bc`](https://github.com/PanoramicaSystems/erdos757-order67/tree/bf086bcb7ee434a5518aa0226a425e558507835c/three-point) with AI agents under his direction. The [GitHub Actions run](https://github.com/fortunto2/erdos757-order67/actions/runs/51054751111) used a fresh Ubuntu 24.04 runner with 4 vCPUs, 16 GB of RAM and the prebuilt Mathlib cache. The proof files were unchanged.

| Step | Wall time | Result |
|---|---:|---|
| `bash verify.sh` | 18 min 8 s | All 502 modules and isolated controls passed |
| `leanchecker --from-export` with one Lean thread | 5 min 10 s | The kernel accepted the closed proof of Theorem 1 |

The second time excludes generation of the export. Both measurements describe this run only. For the exact commands, see [Optional closed proof](#optional-closed-proof) below. The [separate Python job](https://github.com/fortunto2/erdos757-order67/actions/runs/51054751111/job/157635603035) also passed. This AI-assisted replay is a reproducibility check. It does not constitute human peer review.

### Source verification alone

```bash
bash verify.sh sources
```

This requires only Bash, Python and the upstream ZIP. [The reconstruction script](restore.py) fetches [Liu’s pinned archive](https://codeload.github.com/peilinliu66-dev/number-theory-notes/zip/13a5f699f19ba3d0d8a31c215eca3cff9426f656) and reads the individually hashed members. It reconstructs 393 imported modules, three notices and two adaptations, `Lean/Attach.lean` and `corollary/Eight.lean`. Existing files are never overwritten. [The input manifest](Verification/sources.sha256) covers 534 files including the 502 Lean modules and four control files. This check establishes source identity only.

The [attribution notes](THIRD_PARTY.md) describe the changes. The four build drivers and all compiled Lean inputs preserve the checked source bytes. The primary source list `Lean/source.sha256` omits five historical files unrelated to this build. Names such as `PrivateReview757` identify the original test namespace.

### Offline use

Install the exact toolchain first. Supply absolute paths to the local ZIP and a populated Lake package directory containing the pinned Git checkouts and their compiled libraries.

```bash
export LIU_ZIP=/absolute/path/to/number-theory-notes.zip
export PACKAGES=/absolute/path/to/.lake/packages
bash verify.sh
```

The package check verifies the Git revisions. Use trusted, unmodified toolchains and caches. The build rejects an existing project object directory containing compiled Lean modules. Start with a new extraction when repeating the full run.

## Where to read the formal statements

| Scope | Source and declaration |
|---|---|
| Literal exclusion of the split above order fourteen | [ExactClient](Lean/ExactClient.lean), `PrivateReview757.exact_claim` |
| Discharge of the earlier premise | [Completion](Lean/Completion.lean), `Descent.earlier_reduction` and `Descent.complete_exclusion` |
| Endpoint type, split and cut | [Classification](endpoint/Classification.lean), [UniqueSplit](endpoint/UniqueSplit.lean) and [Connectivity](endpoint/Connectivity.lean) |
| Sidon guarantee and attaining examples | [Application](corollary/Application.lean) and [Sharpness](sharp/Sharpness.lean) |
| Definitions using surviving paths, distances and Sidon size | [Questions](literal/Questions.lean) |
| Path formulation of the graph results | [GraphClient](literal/GraphClient.lean) |
| Restricted minimum, ceiling form, order 32 and the obstruction to a smaller unrestricted value | [ArithmeticClient](literal/ArithmeticClient.lean) |

The primary driver [check.py](Lean/check.py) compiles 393 imported modules and 71 project modules, runs typed tests and replays all 464. [extra.py](Verification/extra.py) builds and replays 33 application modules. [literal.py](Verification/literal.py) does the same for five direct statement checks. The drivers require `propext`, `Classical.choice` and `Quot.sound` as the exact axiom set at their named targets.

Two intentional type errors test what the final client demands. An application of the conditional proof without its premise must fail, as must a producer for orders above 23 in place of orders above 14. Both the expected diagnosis and the return status are checked. [isolated.py](Verification/isolated.py) repeats these controls and both positive clients in separate temporary directories.

## Optional closed proof

After a successful build, retain the same package environment. The following commands use `leanexport` and `leanchecker` from the pinned toolchain. The local output goes in `generated/`.

```bash
bash verify.sh export
(cd Lean && LEAN_NUM_THREADS=1 leanchecker --from-export ../generated/closed.export)
```

This export includes the proof of `PrivateReview757.exact_claim` and its dependency closure. The export step checks the name and axiom inventory. The second command checks proof terms in an empty environment. Require the checker’s success message and a zero exit status. This separate replay can need substantial time and memory. The application and literal modules are checked by the main driver above.

Generated private names may vary across builds. In a comparison of two exports, 14 private proof names in `OPL.Liu757.Table` differed only by the suffix `_proof_1` versus `_proof_1_1`. All other records agreed byte for byte. The 502 public `.olean` digests alone do not fix the contents of `.olean.private` files. Check the actual export with the kernel.

## Finite computations

```bash
python3 -I -B Verification/tables.py
python3 -I -B Verification/tables.py --example 32
```

The first command checks the small tables, fourteen-point example, seed and layer data, and sample chains. The second prints a chain example in JSON with its original progressions, cut and Sidon subset. The chain has a two-point separator. See the paper’s separate example checker for the constructions of connectivity exactly three. No Lean proof imports Python output.
