# Order 78 verification note

**Pan Arabica Systems · 14 December 2026 UTC · Preprint v2**

A fresh project build reproduced the proof of **f(78) = 44** at [commit 85eedebb9d1b](https://github.com/PanoramicaSystems/erdos757-order67/tree/85eedebb9d1be36929456a4b76b875d2dac87235/order78). Both the guarantee for every eligible set of 78 reals and the matching example passed. Each unordered pair may contain the same point twice. Neither direction has a degree restriction. The all-orders estimate in Theorem 2 still requires maximum progression degree three.

## What we checked

- A clean project directory used Lean 4.37.0-rc2 and the pinned public dependencies. The rebuilt transfer and the manifest for all 429 inputs agreed byte for byte with [Transfer78.lean](Transfer78.lean) and [PROJECT.sha256](PROJECT.sha256). Its compiler output matched [audit.txt](audit.txt) exactly.
- We appended [Literal.lean](Literal.lean) to a disposable copy of the transfer. It states the two quantifiers directly over finite sets of reals, spelling out the four-point test and both sum conditions. The proof term is the original theorem. This tests agreement of the statements. The [compiler output](literal.txt) records the 21 original axiom reports and one for the expanded statement. All list only `propext`, `Classical.choice` and `Quot.sound`.
- The pinned `leanchecker --fresh -v Literal78` replayed the combined module and its imports into an empty kernel environment. It returned exit code 0 at 08:15:30 UTC after 3,322.828 seconds. The combined source has SHA-256 `23a0e588021835821b8ecdd89de563b4c1948b1603df190f8d97be4677cfec9b`.
- A separate exact computation grouped all pairs with repetition by sum. It found 74 distinct forbidden supports, each of size three. Maximizing the number of selected points subject to those conflicts gave 44. Among 1,426,425 four-point subsets, 5,550 gave five distances and 1,420,875 gave six. The published [example checker](example.py) uses a different method and also checks all 990 sums of a maximizing selection.

These are AI-assisted project checks using the same Lean kernel implementation. A second derivation of the final step reused structural lemmas. External mathematical review remains welcome. This update makes no priority claim and leaves the optimal universal constant open.

## Repeat the additional check

From the repository root, follow the [build instructions](README.md#reproduce) through `bash order78/verify.sh lean` in a clean checkout of v2. Keep that build directory. The following Bash commands use the same toolchain and compiled dependencies. Set `LEAN_BIN` and `ORDER78_DIR` as for the build if you used nondefault locations.

```bash
set -euo pipefail
root="$PWD"
export PATH="${LEAN_BIN:-$root/.public-tools/lean-4.37.0-rc2-linux/bin}:$PATH"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
export LEAN_ABORT_ON_PANIC=1 NO_COLOR=1
work=$(mktemp -d)
cat order78/Transfer78.lean order78/Literal.lean > "$work/Literal78.lean"
cd "${ORDER78_DIR:-$root/build-order78}"
lake env lean -R "$work" -o "$work/Literal78.olean" "$work/Literal78.lean" > "$work/literal.txt"
diff -u "$root/order78/literal.txt" "$work/literal.txt"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec leanchecker --fresh -v Literal78' recheck "$work"
```

The first build verifies the original transfer separately. The extra check uses the new module name so that the explicit statement and the transfer are replayed together. The commands leave all published sources intact.
