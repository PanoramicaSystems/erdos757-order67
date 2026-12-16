# Dependency audit

This finite review uses Peilin Liu's ordinary transversal inequality. The theorem on the asymptotically sharp fraction 5/9 by itself does not give the sharp answer here. Liu's project credits Open Problems Lab and Christopher Gilson for the arithmetic interface and construction. Pan Arabica Systems carried out the order-32 search and subsequent challenges. The previously known chain already supplies the upper bound at this order. No priority is inferred from the references.

## Statement check

The review checked the public GitHub source at revision `13a5f699f19ba3d0d8a31c215eca3cff9426f656`. These are Git blob identifiers for the stated revision.

| Pinned file under Erdos757/OPL | Git blob SHA-1 |
|---|---|
| [Liu757/Final.lean](https://github.com/peilinliu66-dev/number-theory-notes/blob/13a5f699f19ba3d0d8a31c215eca3cff9426f656/Erdos757/OPL/Liu757/Final.lean) | `4ce3cb5b951c0bdf622dc2e4d75d32cf6c117317` |
| [Liu757/Core.lean](https://github.com/peilinliu66-dev/number-theory-notes/blob/13a5f699f19ba3d0d8a31c215eca3cff9426f656/Erdos757/OPL/Liu757/Core.lean) | `a591b8eb0cd2e09ecc637e9c5886a79a77b3a8fd` |
| [HenningYeo/Basic.lean](https://github.com/peilinliu66-dev/number-theory-notes/blob/13a5f699f19ba3d0d8a31c215eca3cff9426f656/Erdos757/OPL/HenningYeo/Basic.lean) | `613effdd48ac126d937313b28f97ded6ff1500a8` |
| [Liu757/Q8.lean](https://github.com/peilinliu66-dev/number-theory-notes/blob/13a5f699f19ba3d0d8a31c215eca3cff9426f656/Erdos757/OPL/Liu757/Q8.lean) | `91affd104010ed42608f5567d437d479b6268edf` |
| [Liu757/Bridge.lean](https://github.com/peilinliu66-dev/number-theory-notes/blob/13a5f699f19ba3d0d8a31c215eca3cff9426f656/Erdos757/OPL/Liu757/Bridge.lean) | `a23ffead2b1c546797de9cc878047da5e36aeee0` |
| [Erdos757/LowerBound.lean](https://github.com/peilinliu66-dev/number-theory-notes/blob/13a5f699f19ba3d0d8a31c215eca3cff9426f656/Erdos757/OPL/Erdos757/LowerBound.lean) | `cfc7f8c819dacc3254f6f78f9148bab5ca033fa1` |

* In Basic the vertices are the union of the sets, every edge must have cardinality three, and distinct edges meet at most once. A transversal intersects each edge. In Core, τ is the minimum size. InQ combines these linear triples, F7Free, Q8Free and the two-spare-label inequality on every nonempty subfamily. It is inherited by passing to a subfamily.
* The five triples forbidden in LowerBound, lines 247–251, are 012, 034, 056, 135, 246 on distinct labels. They are exactly a rim with a disjoint triple partition. In Q8 the two hubs 6 and 7 alternate on the rim cycle in order 0,1,2,3,4,5. Both prohibitions use containment, so extra triples do not rescue a configuration.
* In Bridge, apEdges_inQ takes Is45 for a finite set of reals and supplies all four properties for its progression triples. The accompanying argument also derives these properties directly. In Final, transversal_bound takes InQ and yields 9τ(E) ≤ 3|verts(E)| + |E|. The namespace setup assumes decidable equality and an infinite ambient type. Relabeling each finite abstract support injectively into the natural numbers suffices. The bound uses no arithmetic realization, prescribed edges, criticality, connectivity, named ground size, or first-failure assumption. This point is essential when gluing copies. An empty residual costs zero.
* The alternate degree route refers to the [v3 manuscript](https://github.com/peilinliu66-dev/number-theory-notes/blob/408ba48498f5bb07c29dd7352c6378887fac37f5/JSP-000621.tex), Git blob `b72a4ffa431a13fac1aea91cd0ce431c1f3570b2`. The lead read the statements beginning at lines 273, 826, 983 and 1102. The first-failure discussion preceding Lemma 6 explicitly introduces a fact valid also without an incompatible pair. The exceptional ordinary piece has 14 points and 12 edges. At potential two there is a separate degree-five argument. The bound three needs potential at least three. The proof in this review keeps the quartic problem in full.

This is a source-level hypothesis check. No local Lean 4.36.0 build with pinned Mathlib and no independent kernel or axiom check was available. The support theorem is a cited mathematical dependency. A later Lean replay of those sources would still leave the finite searches to review. No private search depended on network access.
