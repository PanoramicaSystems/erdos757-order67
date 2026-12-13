# Real inputs, the reduction and the upper bound

Pan Arabica Systems · Order 67 · Technical notes

## What is being decided

For a set of 67 distinct reals require at least five distinct positive distances among the six distances on each four points. A Sidon set has distinct unordered pair sums, including pairs of a point with itself. In the original Lean vocabulary the first condition uses at least eleven signed differences (zero plus twice five). The requested value is the worst possible maximum Sidon subset size. In this proof, all claims of an exact value concern order 67 only.

Let H consist of the unordered triples in arithmetic progression (AP) in the set F. There are no equal pair sums on four distinct inputs. An equality a + b = c + d gives |a − c| = |b − d| and |a − d| = |b − c|, leaving at most four distances. Any nontrivial remaining repeated sum is a double matching a pair of distinct points, exactly an AP. Thus deleting a cover of H leaves a Sidon set and conversely. The optimum is 67 − t with t the minimum cover size, including isolates in the 67.

A point cannot be midpoint twice, by the four-distinct sum observation. Thus any nonempty edge subfamily has two more incident vertices than edges or more, since the two extremes are unavailable as midpoints. Two distinct APs cannot share a pair. Translating and scaling the shared pair to 0 and 1, the possible third points are −1, 1/2, 2. Any two among these give at most four distances with 0 and 1. The five-edge F7 and six-edge Q8 exclusions follow below. This puts H and every edge subfamily in C⁺ of High.md.

## The formal starting point

The file [Order67.lean](../lean/Order67.lean) imports ChainUpper. PA757.exact67_iff identifies PA757.Chain.Exact 67 38 with the nonexistence of a real input satisfying PA757.Critical67. See the [audited statements](../evidence/Statement-audit.txt). In particular this is an equivalence for realizable systems. It does not posit, or settle, the nonexistence of an abstract system with the displayed parameters.

Here is the arithmetic behind the reduction. Write n for the number of incident points, m for the edge count, c for the number of nonempty components. For an input without a Sidon 38 one has t ≥ 30 and c ≥ 1. Use the checked PA757.sparse_inequality with linearity, no F7 and hereditary sparsity. Then

    330 ≤ 11t ≤ 3n + 2m ≤ 5n − 4c ≤ 331.

Consequently n = 67, c = 1, m = 65, t = 30. Each proper subfamily has m ≤ 64, n ≤ 67, hence 11t ≤ 329. In particular deleting any one edge lowers t exactly one. Each point deletion lowers t by exactly one too. For its degree d and s additional lost points this gives 319 ≤ 3(66 − s) + 2(65 − d), hence d ≤ 4 and s = 0 at degree four. These are exactly the numerical conditions in Critical67. Without the failure assumption the same inequality bounds t by 30 (with zero trivial), yielding the existing guarantee of 37. The additional exclusion in High.md only needs the real-to-abstract implications and the sparse inequality. It permits more abstract systems than those demanded by the equivalence.

## Midpoints and forbidden configurations

F7 consists of spokes 012,034,056 with sides 135,246. Q8 has spokes on consecutive pairs of a six-cycle, with centres 0 and 1 alternating, as in lean/Q8.lean. For F7 the existing Lean lemma apEdges_F7Free uses ap3 on each edge and linear combinations of equations. For Q8 our new theorem PA757.ap_noQ8 splits the alternatives 2a = b + c or 2b = a + c or 2c = a + b in cyclic spoke order. Every branch gives either two equal labels or an equality between distinct pairs contrary to weakSidon. A contradiction may close a branch before all spokes are used, covering every continuation. The 265 leaves comprise 129 identifications and 136 sum contradictions. The generator searches a rational row span, but the generated proof checks the actual combinations and all case splits in Lean. The printed NoQ8 predicate has an injective map from Fin 8 and exactly the six required memberships. It forbids a copy even when additional triples exist.

## Independent upper certificate

In addition to the checked Chain.upper_all at 67, data/upper67.json contains exact integers, the AP list, a 29-cover and a 38-point Sidon set, with zero-based indices. The construction follows lean/ChainSeeds.lean (base4), ChainAPI.lean and ChainStep.lean using the [anonymous reader’s eleven-point block](https://erdosproblemaday.com/day/757-reader-five-ninths-refereed). Henry Turcotte’s project had previously supplied an order-67 example with the same maximum in [K63/C005](https://github.com/hturcotte1/Erdos-757/blob/19e4584ad10efc9dcff1c781035a97eaeb098fc4/results/FINAL_REPORT.md#L222).

Start with X = [0,1,2,5], a = 0, d = 1. At each of seven steps multiply X by 269 and append 269a + db for

    b in [49,75,83,98,101,117,119,121,159].

Replace (a,d) by (269a + 101d,18d). Let h be the indicator that a chosen AP-free subset meets {a,a+d}. Initially size ≤ 2 + h. Within the block consisting of the nine offsets plus 0 and 269, let w count selected new points and h' the hit on offsets 101 and 119. Then w + h ≤ 5 + h'. This is verified on all 2048 masks using all nine local APs (831 safe masks). Iteration gives size ≤ 2 + 35 + 1 = 38. Scaling preserves every previous AP. The four-state construction also obtains a subset of that size and checks its actual sums.

For a separate check, scripts/upper_check.py reconstructs every AP from its two smallest entries and verifies the explicit list. It checks signed differences on all 766480 quadruples and 741 distinct sums on the claimed subset. Exactly 4096 quadruples have five positive distances and 762384 have six by the other implementation. There are 64 APs. The verifier computes minimum cover by sweeping labels in file order. After processing v it keeps for each membership pattern on the processed labels in still unfinished edges the cheapest partial cover. For either decision at v it insists on hitting all triples ending at v, then removes forgotten labels. All future tests depend only on the retained pattern. This proves the recurrence by induction. The last minimum is 29, agreeing with the 38 witness. Deleting an AP from the certificate was caught. This example only supplies the upper bound on the worst input.

### A short check of the example by hand

Here is a direct way to check both the distance condition and sharpness without iterating through all the quadruples or all 2048 masks. It uses the block credited above. Within a step call the nine new positions A through I in the order 49, 75, 83, 98, 101, 117, 119, 121, 159. Write L,R for the two old positions with offsets 0,269. The new step scales *every* old point by 269.

All scaled old points have residue 0 modulo 269. Divide the residues of all points by d modulo 269, possible since d is a power of 18. The new residues are the nine distinct nonzero offsets. Their unordered pair sums, including doubles, reduced modulo 269 are

        A   B   C   D   E   F   G   H   I
    A  98 124 132 147 150 166 168 170 208
    B     150 158 173 176 192 194 196 234
    C         166 181 184 200 202 204 242
    D             196 199 215 217 219 257
    E                 202 218 220 222 260
    F                     234 236 238   7
    G                         238 240   9
    H                             242  11
    I                                  49

None is zero. Two sums each using one new and one old term can coincide only trivially, since the residues fix the new terms first. A sum of two new terms can equal a sum of one old and one new only at residue 98 or 49. The doubles AA and II force the old term to be L and R respectively, since 2·49 = 98 and 2·159 = 49 + 269. Every repetition inside the table is an actual double versus a sum of two different terms. Thus the complete additional list of nontrivial equalities consists of the progressions

    LAD, AIR, ABE, ACF, BDH, BFI, CEG, CHI, FGH.

No two on this list share two points. A new progression meets the scaled old set in at most one point. At the seed the only nontrivial equality is 0 + 2 = 1 + 1. By induction no two disjoint pairs have equal sums and each four points contain at most one progression. An equality of positive distances from disjoint pairs would give a forbidden equality of pair sums. An equality from overlapping pairs gives one progression. Therefore every four points have at least five distances, and the exact number of progressions is 1 + 7·9 = 64.

For the bound on choices, let T be the omitted positions among A through I. It must meet the seven internal triples, from ABE to FGH. Each letter hits at most three, so at least three letters are needed. No three-letter cover can use A, D or I, for the following reasons.

* After using A, five triples remain. Only H hits three of those. Using H leaves BFI and CEG disjoint.
* After using D, six remain. Only C and F hit three each, and both hit ACF.
* After using I, five remain, with each letter hitting at most two.

Thus choosing L or R forces at least four omissions because T must then meet AD or AI. If neither E nor G is chosen, T already contains both. Four triples ACF, BDH, BFI, CHI remain, and each further letter hits at most two. A, D and I each hit only one of them. In that case four omissions are necessary, and five are necessary if L or R was chosen. In symbols, |T| ≥ 4 + h − h′. This proves the claimed w + h ≤ 5 + h′.

For equality keep 0,2,5 at the seed and positions B,C,D,E,F at each extension, scaling as specified. These are exactly the indices in data/upper67.json. None of the listed progressions is contained in this selection. All 3 + 7·5 = 38 points therefore have distinct unordered sums with repetitions allowed. The construction and this counting argument provide a short check of the upper side only. The universal guarantee needs the rest of the proof.
