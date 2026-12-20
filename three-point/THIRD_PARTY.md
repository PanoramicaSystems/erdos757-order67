# Third-party sources and acknowledgements

The sources and versions below identify earlier work. References to researchers and software do not imply an endorsement of the present results. The licenses supplied with the dependencies remain applicable to those materials.

## Hypergraphs and transversals

Peilin Liu, *Five ninths for Sidon subsets of (4,5)-sets*, Proposition 4 and the supplementary transversal argument, supplies two results used in this proof. See [the manuscript](https://github.com/peilinliu66-dev/number-theory-notes/blob/408ba48498f5bb07c29dd7352c6378887fac37f5/JSP-000621.tex) and [the pinned Lean project](https://github.com/peilinliu66-dev/number-theory-notes/tree/13a5f699f19ba3d0d8a31c215eca3cff9426f656/Erdos757). The upstream project includes the [Apache License 2.0](https://github.com/peilinliu66-dev/number-theory-notes/blob/13a5f699f19ba3d0d8a31c215eca3cff9426f656/Erdos757/LICENSE). Its two original README files and license are retained in the reconstructed tree under `Lean/OPL/`.

Christopher Gilson and Open Problems Lab supplied the [earlier Lean infrastructure](https://github.com/kyleglsn22-spec/Erdos757-palomar/tree/0e256b516bda5c2f4c2b18f5b81cbc39dfc8e7c8) under Apache-2.0. The Henning–Yeo `Basic.lean` file is taken via Liu's version, which adjusted the imports. Open Problems Lab's [discussion of PAIR-E and F3](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889fbc6274c1eddd67692e3d750474b152/explorer/erdos757/aprime/README.md#L426-L461) and [three-point cases](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889fbc6274c1eddd67692e3d750474b152/explorer/erdos757/aprime/ATOM3C.md#L104-L115) inform the mathematical questions considered here.

The project uses 393 Lean files from the pinned Liu tree. Of these, 390 are unchanged. The following changes are marked in the files.

- `Imports.lean` changes the real-number import for Lean 4.37.0-rc2.
- `Q8.lean` retains the eight-point predicate. The arithmetic proof appears separately in `corollary/Eight.lean`, which uses the local progression namespace and the original predicate.
- `Final.lean` retains the combinatorial results, removing the arithmetic bridge and the declarations depending on that bridge.

The beginning of `Lean/Attach.lean` adapts the peeling argument of Liu's `Peel.lean` to the attachment proof.

## Real sets and examples

The progression reduction builds on [Jie Ma and Quanyu Tang](https://arxiv.org/abs/2602.23282v2). The file `corollary/Progressions.lean` adapts lines 7092–7098 and 7121–7670 of [Amin Ouahchi's Solution.lean](https://github.com/aminouahchiao-lab/erdos757-eight-fifteenths/blob/c7e4f6785ac09c1636f9aaa63546f5990e16d8a7/Solution.lean), [Apache-2.0](https://github.com/aminouahchiao-lab/erdos757-eight-fifteenths/blob/c7e4f6785ac09c1636f9aaa63546f5990e16d8a7/LICENSE). These progression lemmas derive from Gilson and Open Problems Lab, including `LowerBound.lean` and `EightN.lean`. The excerpt adjusts imports, namespace and bounded quantifiers, and uses the existing definitions and lemmas for the support and the forbidden seven-point configuration. See `corollary/LICENSE-Progressions`.

The Sidon and admissibility definitions derive from Formal Conjectures under Apache-2.0.

- Copyright 2025 The Formal Conjectures Authors. [Combinatorics/Basic.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/Basic.lean)
- Copyright 2026 The Formal Conjectures Authors. [ErdosProblems/757.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/757.lean)

The 14-point example is due to [Rustam Salavatov, Table 5](https://hexagonmath.org/pdf/2612.01492v1), via [Open Problems Lab's data](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889fbc6274c1eddd67692e3d750474b152/explorer/erdos757/slack/blocks.py). Credit Henry Turcotte for the earlier enumeration of types. The eleven-point construction is due to [anonymous contributor 7bkzb8](https://www.erdosproblemaday.com/submission/7bkzb8). The all-size chain argument builds on [wearewell124578, Sections 1 and 4](https://github.com/wearewell124578/mymathgame/blob/e506b71376fc5bbab2b6ec864bf9d4adc349d50e/CHAIN.md).

## Proof dependencies

The Lean version and the package revisions are pinned in `Lean/lean-toolchain` and `Lean/lake-manifest.json`. Locally generated proof exports incorporate terms from [Lean](https://github.com/leanprover/lean4/tree/97c12b4b3a30da846df0acb6ea9bedffa21428ea), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc) and their dependencies. The accompanying license files in `Certificate/Notices/` cover Lean, Mathlib, Cli (MIT, Copyright (c) 2021 mhuisi), and the seven additional Apache-2.0 packages plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq and batteries.
