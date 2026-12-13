# Erdős problem #757: 8/15 ≤ c (Lean)

A Lean proof that every finite (4,5)-set of reals contains a Sidon subset with at least 8/15
of its elements, stated with the definitions of
[Erdős problem #757](https://www.erdosproblems.com/757) in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures):

```lean
theorem Erdos757EightFifteenths.eight_fifteenths_le_sSup :
    (8 / 15 : ℝ) ≤ sSup {c : ℝ | IsAdmissible c}
```

The informal proof is in
[the paper](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound).

## Files

- `Challenge.lean`: the statement (with `sorry`), definitions copied verbatim from formal-conjectures.
- `Solution.lean`: the proof. Namespace `E757` proves `15τ ≤ 3n + 4m + 2c` for linear 3-uniform
  `F₇`-free hypergraphs (`E757.main_ineq`); the rest applies it to the hypergraph of three-term
  progressions of a (4,5)-set.
- `comparator.json`: the declaration compared by Comparator and the permitted axioms
  (`propext`, `Quot.sound`, `Classical.choice`).
- `formalization.yaml`: metadata for the Palomar registry.

## Build

Lean `v4.37.0-rc2`, Mathlib `v4.37.0-rc2`:

```
lake exe cache get
lake build
```

## Credits and licence

Apache-2.0 (see `LICENSE`). `IsSidon` and `IsAdmissible` are copied from
google-deepmind/formal-conjectures (Apache-2.0, © The Formal Conjectures Authors). The lemmas on
progression hypergraphs in `Solution.lean` are copied, with changes listed there, from
[kyleglsn22-spec/Erdos757-palomar](https://github.com/kyleglsn22-spec/Erdos757-palomar)
(Apache-2.0, Christopher Gilson), and the hypergraph definitions follow
[open-problems-lab](https://github.com/kyleglsn22-spec/open-problems-lab).
