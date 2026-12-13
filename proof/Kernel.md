# What the Lean proof checks

Pan Arabica Systems · Order 67 · Technical notes

## Reading from the conclusion

Begin at [Final67.lean](../lean/Final67.lean). The statement of interest is

    PA757.Review.exact67 : PA757.Chain.Exact 67 38

Opening Chain.Exact gives a universal lower bound and an existential upper bound. The first applies to every 67-element finset of reals satisfying Is45. Is45 asks for at least 11 signed differences, including zero, on every four-element subset. Nonzero differences come in opposite pairs. IsSidon allows the two summands to be equal and accepts only equality of the two ordered pairs up to reversal. Choice67 and Final67 also give a subset of **exactly** 38 elements as a finset, by taking a subset if necessary. The upper statement has a single 67-element witness and quantifies over every Sidon subset of it.

The entry module for the combined replay is [Statement67.lean](../lean/Statement67.lean). Its theorem PA757.Review.sharp67 supplies a second formulation entirely in terms of finite sets of reals. It forms distances by taking b − a over all a < b in the four-point set. For sums, the tests a ≤ b and c ≤ d select one order for each pair and include both doubles. The proof checks both directions of each conversion, including the signed-difference cardinality bound. This provides a direct check on the definitions underlying the reported answer.

There is an additional audit in [lean/Minimax67.lean](../lean/Minimax67.lean), separate from the 272 modules. Check67.lengths uses both orders of every pair of distinct points and takes the absolute difference. Check67.pairs includes exactly those pairs with first member at most the second, including doubles. Check67.collisionFree asserts that taking their sums preserves the cardinality. Finset.card_image_iff identifies this with injectivity. Check67.best takes the maximum cardinality over the qualifying subsets in the powerset of A. The supremum is finite and at least 38 on each eligible input. A witness realizes 38, and the nonempty set of all possible values therefore has natural-number infimum 38. This yields Check67.value. The main proof has no dependency on this additional check.

The order-specific input is [Order67.lean](../lean/Order67.lean). Its reverse implication in PA757.exact67_iff uses both its obstruction theorem and the supplied upper construction. The only new task for that implication is PA757.Review.no_critical67. The latter instantiates the three predicates of [Conclude.lean](../lean/Conclude.lean) as follows.

| Needed statement | Discharged by | Role |
|---|---|---|
| SubcubicInput | Tables.psi_checked, Close22 | Lower bound on Z, congruence and leaf rows through 65 triples |
| No21Input | Tables.no21_checked, Final67 | Cut-free subcubic (21,18,9) impossible |
| SmallInput | Tables.small_checked, Finish17 | Simultaneous covers PQR and P32 and leaf constraints on the tight tens and seventeens |

Here and below Tables and Psi are under PA757.Review. All systems in the new proof are finite families of finite sets of reals. No discretization of the input reals is needed. Every label used in a table is transported by a map to real points.

## Where the structural work occurs

The four files ending in `-list` in `scripts/` group the formalization into stages. The following short paths through them explain the dependencies. In these notes a module name stands for the file of that name in lean/.

* **High degree.** Q8 proves the six-spoke exclusion by exact linear combinations for all midpoint choices. Simultaneous proves the arbitrary-subset deletion rule and maximality. Contacts through Large give the cost of incompatible contacts and the large positive component lemma. Numerics and Base67 turn the subcubic inputs into tight rows and a weight bound. Demand through Duo treat minimal failures of four demands on components. Small and Tight propagate the tight classification. Stage, Merge, Eight and Next allow restoration before counting, including the exceptional positive component on eight points. Satellite, Bridges and Counting carry out the assignment and charge from High §6. Conclude combines the results.
* **Local estimates.** Pack through HallCost construct the packing, marks, splitting, loss and capacity arguments. Five and the later applications keep the three-atom exception in Local §3. The other local modules prove the successive reductions through Medium. LowRows states the exact local input. The hypothesis Prior M means that the potential val, written F in Local.md, is nonnegative for all smaller allowed cut-free systems by **edge** count.
* **Subcubic induction.** Outer separates the outer induction from the strengthened inner assertion Target. A possible failure is represented by Challenge. The files from First through FinishOuter give contradictions or preserve all required conclusions through each move. The proof of no_challenge is independent of any instance of the finite assumptions. In particular its input at 21 is phrased negatively as a consequence of Target. This matters for the order of proof below.
* **Finite verification.** Charts through Final67 supply the three statements above. The finite verification is internal to Lean. No census output is read by Lean.

The results in High.md, Local.md and Subcubic.md explain the mathematics. The proof terms can make different intermediate choices. For example, an impossible branch can be excluded immediately by the formal proof, whereas the paper argument might retain the corresponding numerical alternative. The auxiliary orders are used only in the proof for 67.

## How a finite certificate works

A grid is a list of lists of natural numbers. To model a system, apply a label map to the entries, take a finset in each row and then a finset of rows. The map in Model need not be assumed injective. For bounded labels below n, the union has at most n points. If there are at least n actual points, equality proves surjectivity onto the vertices and injectivity on the entire range. Likewise m rows for m actual edges preclude repeated edges. These are the Chart and Slice arguments. They permit exact incidence, degree, disjointness and adjacency tests. When reusing a discarded label or deleting a row, the relevant restricted statements are reproved. No symmetry of the input is assumed.

Restoration lists are Lean definitions. MatchPick and RestoreGrid prove coverage of every choice of disjoint pairs on the permitted labels, including either order of an unordered pair when it matters. TableCert.certify and CubicNotes.cubicTest check one certificate for every entry and require both lists to end together. Possible witnesses are a cover of size less than t, two leaves on a common edge in a nonsingleton cut-free graph, a forbidden F7, a degree above three in a subcubic case, two different edges sharing two points, or an explicit map into a listed model. In the last case the labelled images of the representative's rows cover the required rows. The cardinality bound forces equality on interpretation. Thus the conclusion of either verification is an existential membership in the representative list. No count of isomorphism classes is used in this inference.

For the representative checks, each label has a natural number whose bit k says that the point occurs in cover k. CoverBits checks that every nonempty column hits all edges and uses at most t points. In applications t is a proved lower bound, so each used column certifies a minimum. In particular this method can safely use a small selection of minima. It never needs to infer incompatibility from the absence of a column. Such absences can enlarge a subsequent list of possibilities.

TableFacts combines the following tests, under the hypotheses given in Facts.

* For 10 and 22 the table identifies at most one eligible point and checks that it is a leaf if present. For a degree-two point claimed ineligible, the table supplies a witness to the forbidden proximity between the two pairs of neighbours. The corner test at 22 redoes the eligibility bound after deleting a specified degree-two neighbour of a leaf. The point tests supply covers for every required compatible pair. In particular incompatible low pairs must lie on an edge, and incompatible pairs on a ten must involve a leaf.
* For subcubic 10 and 22 with a leaf the test supplies a minimum meeting any three disjoint low requests of two nonadjacent points each. For tight 10 and 17, PQR asks to hit two nonadjacent pairs and any further disjoint pair, provided augmenting the first two pairs by a common new centre is admissible. A failed request can therefore be discharged by an explicit forbidden configuration in that augmentation. P32 asks to meet a nonadjacent pair and at least two of three distinct outside points. At 10 it requires a leaf outside all five positions. At 17 no extra point is required, and every leaf is excluded. See Small for exact quantifiers.
* An important sufficient test for three requests fixes two disjoint pairs and checks, via bitwise intersection, which other points can be taken with both. If all but at most one permitted outside point can be taken, every third pair works. ThirdBits, Waivers, GivenPair, TableThree and TableTwo prove the implications used, including the cases with extra conditions. All numbers here are unbounded natural numbers in Lean.

The generators supply witnesses and relabellings. The large checks of concrete booleans in the review modules use reduction in the kernel with `decide +kernel`. The proof of each implication from a boolean to a mathematical conclusion is separate.

## Constructing the local input without assuming a census

**Ten.** In the subcubic row (10,7,4) some degree is three, by summing degrees. Deleting such a point leaves four triples on at most nine points with cover number at least three. No three of these can pass through one point. In the intersection graph of the four triples two independent graph edges would give a two-cover. Hence either three triples are disjoint or three have the three distinct pairwise intersections of a triangle. In the first case the fourth meets each of the three disjoint triples since there are only nine points. In the second the fourth is disjoint from the other three by the same two-cover obstruction. These are starGrid and triangleGrid. In a tight ten with a high point, deleting it leaves three disjoint edges on nine points. All the restorations add disjoint internally nonadjacent pairs on nine old labels through the new point.

| Construction | Entries | Small cover | Two leaves on an edge | Mapped |
|---|---:|---:|---:|---:|
| Star, three pairs | 372 | 328 | 12 | 32 |
| Triangle, three pairs | 373 | 294 | 19 | 60 |
| Three singles, four pairs | 324 | 0 | 0 | 324 |

There are four target grids in the first two cases together and one in the third. The two subcubic grids having a leaf are normalized with that leaf at 0 and its support at 012. Their ordered incompatible low pairs must be among 01, 02, 10, 20, where each string here denotes two labels. TenStart through TenDone check these facts, using the cover and position certificates.

**Twenty-two.** The finite local input in LowRows only needs (22,17,9) in the presence of a leaf or an incompatible low pair, under Prior 17. These are conditions on actual uses of the local input. In particular the earlier-edge hypothesis is available whenever the low induction invokes this row. Its use to prove the following classification does not assume the induction at 17 edges. Here val is at most 36 and the ten-point results are already available unconditionally.

* If there is an incompatible pair of degree sum four, Pair22 applies the pair-deletion estimates. A nonadjacent pair would have all its links served. In the adjacent case the one singleton and two pairs reduce to two ten-point pieces. The costs and low incompatibilities force both pieces to have a leaf and both pairs to cross. If there is no leaf the original incompatible low pair has degree sum four. A leaf with a cubic corner also gives this case. Writing the two lost points as x,y, the triples rebuilt are xyz, xia, wjb, with w either x or y. The pairs zi,zj in one piece and ab in the other are among the four allowed ordered pairs above. ReverseFive and JoinedTens recover the actual triples, allowing both choices of w.
* The remaining leaf has two degree-two corners, since a second leaf on the support is impossible. Call the support uxy and the two other triples xia, yjb. Trimming the support gives four external marks. Meet22 rules out the independent-marks alternatives at this size. Adjacency must be across the two arms, say ijp. Replacing p by a fresh q on ijp gives the two rooted tens. The first has q as its leaf with i,j its corners, and in the second pa,pb are ordered contacts as above. Return22 establishes which side the other endpoints are on. The restoration undoes this change and reuses the lost name for u.

For the first construction the 192 entries give 64 excess degrees, 32 linearity failures and 96 maps. The second gives 48 entries, 16 excess degrees and 32 maps. Together these have 37 target grids. The lemma Stage.coverage of Close22 proves the disjunction for every required input. The two boolean checks of GridAct and representative proofs from Grid22All finish local_checked. Consequently no_challenge is now applicable, yielding psi_checked.

## How 17 and 21 are handled inside the induction

At (17,13,7), Z = 0 and S < 0. At (21,18,9), Z = 1 and S < 0. Thus both satisfy the entry tests val ≤ 17 and S < 0. Outer.Target carries extra fields at precisely these rows. The field at17 asserts a structural description Roots17. The field at21 asserts the **negation** of a predicate Guard21 defined in Guard21.lean. This predicate has two parts.

1. Every cut-free allowed (17,13,7) satisfies P32.
2. None of the four specified traces of a cubic-point deletion can occur with its required three unmet demands in a linear F7-free extension.

No assumption of the truth of Guard21 is needed to establish the strengthened induction. In a failure of the strengthened conclusion at 21 one can reason under Guard21. In particular the reductions either exclude that failure directly or supply one of the four explicit traces contradicting Guard21. Afterwards, and independently of such a failure, the 17-point result and all four trace checks prove Guard21. This is why the use of a 17-point fact at 21 is well founded.

**Seventeen.** For an allowed cut-free seventeen, the nontrivial two-contact termination of the induction yields two tens. One has an incompatible low pair and the other a leaf, whose triple is removed with the leaf before identifying its corners with that pair. This is Roots17. In detail, the price and size tests on the terminal rows in the proof of Target leave the 17 case here, and the argument retains the actual split at that termination. Bare17 now substitutes the two labelled tens on each side. There are 2·2·4 = 16 maps to six representative grids. If a tight seventeen instead has a high point, its removal leaves a tight ten and two single triples. SmallRows and Trio17 use only the small tight parameters and four-demand constraints to obtain this split. All contacts on the ten are on a single leaf support. A high ten with a leaf gives one more choice of model besides the two subcubic ones. Choosing four disjoint pairs on the nine positions of these three triples, with each pair crossing between triples, gives 972 entries. Of these 756 have covers of size at most six and 216 map to four further grids. Options17 and Raise17 prove coverage. GridSeventeen checks the entries and Grid17All the properties. Finish17 discharges SmallInput, and Library20.serve17 gives the first clause of Guard21 for the allowed subcubic family.

**Why traces suffice at 21.** In the proof by contradiction, the strengthened form of the main reduction to (n−4,m−5,t−2) needs a separate argument from (21,18,9) to (17,13,7). See Challenge.down in Descend. At a cubic deletion with two pieces and one joining triple, the combined requests consist of the three links and the join. The assignment argument of JoinHeavy through JoinPair forces a single-edge side if a failure is to persist. In the relevant 17-point opposite side two positions of one demand give an internally nonadjacent pair. Choose an opposite-side point of each of the other three demands. Each of the three choices of two of these points together with the pair would already suffice, since the single edge can meet the remaining demand. Coincidences reduce to ordinary compatibility. Otherwise apply P32. This is the argument of JoinedSmall. In the unjoined two-piece descent the resulting 17 would have a leaf, impossible by the low potential bound. See IslandEnd.

For a cut-free cubic deletion from the 21 row, the resulting K has parameters (20,15,8). The deleted centre is fresh for K, and the three links are disjoint pairs, internally nonadjacent, with endpoints of degree at most two in K. No minimum in K serves all three. Otherwise it would cover the original 21 with eight points. CubicView and the later reductions remember the actual extension containing all three spokes, as recorded in Residual20. The four terminal descriptions Trace20 are the following.

| Constructor | Where required in the induction | How it is reversed |
|---|---|---|
| direct | AtomCost, Transfer | Restore two points to an eight and a ten. One new point is a leaf. The two doubleton links therefore both use the other new point. One link crosses, and the second is allowed to lie on either side or cross. |
| swap | BothFirm, Transfer | On one of the 8 and 10 pieces undo a replacement on a leaf triple. Name its two corners in either order, reuse the leaf label for a new leaf and restore both arms. The remaining two contacts can be on either side. |
| push | Push | Remove the specified edge of a seventeen and restore a leaf with two arms. All four exterior marks are unavailable in the trimmed system. A verified six-cover through any of them therefore excludes that choice. |
| arc | ArcJoin | Take the two triples through a degree-two point of a seventeen. Preserve one on renaming that point, order the other two endpoints of the second, and restore the three triples of the arc. |

These are implications at terminations in a reductio. There is no claim that an arbitrary (20,15,8) system, or an arbitrary cubic deletion in isolation, lies in these lists. The proof by induction rules out the other possibilities. The only two-piece sizes needed in the first two traces are (8,5,3) and (10,7,4), in either order. At eight, any two cubic points would cover all five edges by linearity. Hence there is at most one such point, and the degree sum implies at most two leaves. Their supports and the possible cubic point occupy at most seven points. Deleting a degree-two point off them leaves three edges covering the other seven points, with cover number at least two. This is a path of three edges. Of 34 augmentations by two pairs, 16 have small covers and 18 map to two grids. See EightPoint, EightStem and Grid8.

Restore20 describes the four lists. The coverage lemmas are direct_model, swap_model, push_model and arc_model, combined in TraceClosure.guard. In the table, the right column is cumulative in the indicated order. The order itself is immaterial.

| List | Entries | Degree too high | Repeated pair | Mapped | Grids so far |
|---|---:|---:|---:|---:|---:|
| direct | 1576 | 604 | 460 | 512 | 68 |
| swap | 176 | 40 | 0 | 136 | 93 |
| push | 1334 | 652 | 82 | 600 | 192 |
| arc | 288 | 0 | 0 | 288 | 192 |

Each mapped grid must fail the Residual20 specification. On some grids there really are triples of requests which cannot be met. Screening uses the same two-pair test with an explicit fallback over third pairs. If a triple is unserved, the certificate maps the five edges 012,034,056,135,246 injectively into K with the three spokes restored. The forbidden configuration can have an old vertex as centre. Checking just the newly restored centre would miss possibilities. The original system contains this extension, so its F7 exclusion applies. FullStar and Screen20 prove the soundness. The Grid20Book files and Grid20All check all 192 grids. No sparsity or Q8 hypothesis enters this exclusion. A connected subcubic 21 with 18 edges is noncubic by the degree sum, so TraceClosure.no21_of_guard and Final67 now prove precisely No21Input.

The independent program scripts/verify20.py reads these grids from the Lean text. On each grid it checks all 7-subsets and 8-subsets, verifies the cover columns against the full set of minima, then tests all disjoint triples of low nonadjacent pairs. It finds 141,809 minima in aggregate. Of 4,676,110 triples, 54 fail the cover test on 21 of the grids. On each failure it searches independently for the centre and three spokes with the other six points partitioned into two triples, and checks the stored F7 records. All 54 failures have such witnesses. This computation audits the representative tests only. Coverage of the lists is proved in Lean. A missing row and a missing F7 witness are rejected independently. In Lean, Tables.omitted_control in TenList drops a certificate from the star list and evidence/Missing.lean removes one F7 witness for grid 34. Both damaged checks reduce to false.
