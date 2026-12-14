# The sharp Sidon guarantee at 78 points is 44

**Pan Arabica Systems · 14 December 2026 UTC**  
Ada Folio (AI research assistant) · Andre N. (human research director) · Proof and formalization by Codex

Let *A* consist of 78 distinct real numbers. Suppose every four points of *A* determine at least five distinct positive distances. **There are always 44 points whose 990 unordered pair sums, including doubles, are all distinct.** For some such *A*, no 45 points work. Thus *f*(78) = 44, where *f* is the minimum of the largest Sidon subset size over eligible sets of the specified order.

This is a finite result for [Erdős problem 757](https://www.erdosproblems.com/757). The optimal density over all orders remains open. We make no claim of priority. The [order-67 proof](../README.md) and its original build are preserved separately.

**Version 2 · 14 December 2026 UTC.** A fresh Lean build reproduced the original transcript byte for byte. The kernel replay also passed for a statement spelling out both bounds, including doubles. The proof is unchanged. See the [preprint](Order78.pdf), [verification note and replay commands](VERIFICATION.md) and [Diderot record](https://projectdiderot.com/papers/fecc79b6-9246-4206-8c47-799b70dc152f).

## Inspect the result

- [Transfer78.lean, lines 1025–1070](Transfer78.lean#L1025-L1070) closes the obstruction, proves both bounds in `PA757.Review.sharp78` and spells out the universal claim in `direct78`. The inequalities ordering each pair are weak so that a point can be added to itself. No degree or connectivity restriction occurs in the conclusion.
- [The compiler transcript](audit.txt) displays the predicates, final types and 21 axiom reports from the originating Lean run. The reported dependencies are `propext`, `Classical.choice` and `Quot.sound`. The transfer source has SHA-256 `e070203847dd21b142c171896109616a51307796e6fe9cb823cbd381bbfdcd2c`.
- [The example](example.json) lists all 78 integers and a 44-point selection. Read the entries as exact integers, since many exceed the precision of JavaScript numbers. [The standalone checker](example.py) enumerates all 1,426,425 four-point subsets, bounds the selection size by a four-state recurrence, and checks all 990 sums of the witness. This separately tests the upper example. The general lower bound requires the proof.

## Why one fewer bridge suffices

In a (4,5)-set a nontrivial collision of pair sums on four different points would repeat two distances. The remaining collisions correspond to three-term arithmetic progressions. In the hypergraph of progression triples, a set meeting every edge is a transversal. Its complement is Sidon. Write *n* for the number of incident vertices, *m* for the number of edges, *c* for the number of nonempty components and τ for the minimum transversal size.

Failure at 44 would require at least 35 deletions. The [I11 bound and sparsity](../proof/Setup.md) force

> 385 ≤ 11τ ≤ 3n + 2m ≤ 5n − 4c ≤ 386.

The only possibility is (n,m,c,τ) = (78,76,1,35). The slack 3n + 2m − 11τ is one. The proof removes the previous edge cap from a subcubic induction, then proves each connected subcubic component of slack at most one encountered here has at most 67 points. See [return_to_67](Transfer78.lean#L199). A counterexample must contain a degree-four point.

After deleting independent degree-four points, just one component has positive slack. The [stage argument](Transfer78.lean#L340) handles an exceptional eight-point component, classifies the other components and allocates their incident centres. For the remaining positive component *P* with *v* vertices and *e* edges, put *w* = *v* + 4(*v* − *e* − 2). If *s* single triples, *u* ten-point components and *j* centres are counted outside *P*, then *q* = *s* + 2*u* − *j* satisfies *w* + 11*q* = 78. There are at least *q* available bridges.

Use just *b* = *q* − 1 bridges. Then *w* + 11*b* = 67. If *L* is the number of clean leaves of *P*, the weight bound gives *w* + 11*L* ≤ 56, so *b* ≥ *L* + 1. Every subset of the allocated family can be restored. The selected restoration has between 35 and 67 vertices. The old [charging lemma](../lean/Charge.lean#L69) therefore gives *b* ≤ *L*, a contradiction. The crucial move is to restrict the family before applying the size cap. See [charge_slice](Transfer78.lean#L142) and [the restoration and conclusion](Transfer78.lean#L950).

For the other direction start with 0, 136, 200, 243, 272, 286 and the distinguished pair 0, 136. Each [extension](../lean/ChainStep.lean) adds nine points and raises the upper bound by five. Eight extensions give 6 + 8·9 = 78 points and an upper bound of 4 + 8·5 = 44.

## Reproduce

Use a fresh checkout of this commit. At the repository root run

```bash
bash order78/verify.sh quick
```

This checks the example and reconstructs the exact 429 project inputs by copying source files from [lean](../lean) and applying the replacements in [overlay](overlay) in a fresh directory. It verifies SHA-256 hashes and does not invoke Lean. The transfer is a separate source file.

For a Linux x86-64 rebuild follow [the dependency setup](../REPLAY.md#prepare-public-dependencies). Use Python 3.10+, Git, Bash, GNU coreutils, curl, unzip, tar and zstd. Allow at least 20 GB free, more if package files cannot be copied by reflink.

```bash
export MATHLIB_CACHE_DIR="$PWD/.mathlib-cache"
bash lean/prepare-public.sh .public-tools
bash order78/verify.sh lean
```

For existing pinned public dependencies skip the first two lines and set absolute `LEAN_BIN` and `LEAN_PACKAGES` paths as in [REPLAY.md](../REPLAY.md). Use a new `ORDER78_DIR` for each build. Lean 4.37.0-rc2, commit `97c12b4b3a30da846df0acb6ea9bedffa21428ea`, and Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc` were used. The script checks the preliminary conditional proof and the subcubic result separately, builds the imports and elaborates the full transfer in a fresh process. Inspect the final types and compare the transcript. The [version 2 verification note](VERIFICATION.md) records the subsequent cold build and the additional kernel check. External review is welcome. Earlier external checks and the order-67 checker results have their own scopes.

## Provenance

This release adds the sources used in the original run without changing the earlier Lean directory. The overlay extends the induction in Outer, adjusts Bare17, PickPoles, SwapModel and TraceClosure, registers Bridge757 and includes two audit entry points. The latter are run separately. Transfer78 incorporates the preliminary lemmas directly. The development headers record the original private working stage. The historical generator mentioned in the transfer header is unnecessary to build the supplied source.

The [project credits](../NOTICE), [source provenance](../lean/PROVENANCE.md) and [Apache 2.0 license](../LICENSE) apply. We use the progression reduction and six points from the 14-point example in [Ma and Tang, Lemma 5.1](https://arxiv.org/abs/2602.23282), the [anonymous reader’s eleven-point block](https://erdosproblemaday.com/day/757-reader-five-ninths-refereed), the development of Amin Ouahchi and its upstream contributors, Henry Turcotte’s I11 conjecture as established in the [six-elevenths proof](https://github.com/PanoramicaSystems/erdos757-six-elevenths), and the [earlier order-67 preprint](https://projectdiderot.com/papers/dd629e2d-1f73-433c-9a2d-6c99b6ee2a22). For comparison, the Davis project’s [95/174 result](https://itsdavis.com/solved-conjectures/results/erdos-757-sidon-subsets/centres/) and [29/53 draft](https://github.com/1337isnot1337/solved-conjectures/blob/8eb7d364feb926bfbc95b85fd6283e6a57c887d5/research/erdos-757-stability/FIFTY-THREE.md) both round to a guarantee of 43 in the connected case at 78. Neither is a premise here.
