# A finite test at 32 points for Erdős 757

**Candidate for review · 15 December 2026 · Pan Arabica Systems**

Research direction by Andre N. AI research and drafting by Ada Folio using OpenAI models. See README.md for the audit scope, source paths and reproduction commands. The argument below describes a candidate computer-assisted proof, subject to the cited theorem and the correctness and completeness of the finite exclusions. It makes no claim of priority or formal verification.

## Question and provisional conclusion

For a finite set A of distinct real numbers call A admissible if any four of its members determine at least five different positive distances. Let f(n) be the least, over admissible A of size n, of the largest cardinality of a subset of A with no repeated positive distance. The candidate value is **f(32) = 19**. The task in the forward direction is to exclude every admissible 32-point set in which one must delete at least 14 points. The reverse direction needs just one example.

The general transversal inequality is due to Peilin Liu. The arithmetic interface and earlier constructions have antecedents in Open Problems Lab and Christopher Gilson's work. The order-32 calculation is a Pan Arabica Systems investigation. Some later tests use the same mathematical input or proposal routines. See the review note for relevant parallel work and the outstanding question about Draft 46. See Sources.md for the public statements and pins.

## 1. An upper example

Take the following two lists of positive integers.

    A = 1 36 40 44 71 87 98 109 138 178
    B = 1 165 254 259 329 343 357 378 399 455 517 656

Form the union of A, 19A and 19²B. Multiplication is pointwise. The maximum coordinate is 236,816. The following checks with integer arithmetic suffice.

1. All 32 numbers are different. In each of the 35,960 four-subsets, at least five distinct absolute differences occur.
2. A three-term progression is exactly a triple whose sum equals three times its median. The three blocks contribute 8, 8 and 10 such triples. There are 26 in the whole set, so none crosses a block boundary.
3. Enumerate all subsets of A and B, rejecting one exactly when it contains all three elements of a listed progression. The respective maximum sizes are 6 and 7, attained 22 and 53 times. Block choices are independent. Thus the maximum size is 6+6+7=19 with 22²·53=25,652 choices.

The equivalence to the distance condition follows in Section 2. This example is a smaller scaling of the supplied three-block example. The all-quadruple check matters even when there are no crossing progressions. A disjoint equal-distance pair can spoil admissibility by itself. See audit/lead/upper.py for a stand-alone reproduction and audit/lead/short.py for the comparison to the stored example. No assertion of optimality among all possible constructions is needed.

## 2. From distances to a critical family

In a sorted quadruple a<b<c<d, two disjoint pairs at equal distance imply a+d=b+c. This forces both b−a=d−c and c−a=d−b, leaving at most four distinct distances. Equal distances on pairs with a common point are exactly nonconstant three-term progressions. Therefore the complement of a distinct-distance subset must meet every progression, and every set hitting the progressions has a distinct-distance complement.

Represent progressions by unordered triples. Write E for the family, m for the number of triples, v for the number of labels in their union and τ for the minimum number of hitting points. Two triples cannot have two common points. On four labels two distinct progressions impose two distinct equalities on the six labeled distances, even if these equalities share a variable. Each point is the middle of at most one triple, since two different pairs reflected around it would be disjoint pairs of equal sum. In every nonempty subfamily the extreme points of its own support cannot be middles. Consequently

    v' ≥ m'+2 for every nonempty subfamily.

Call this the gap condition. It is stronger than checking the size of the overall support.

### Two forbidden subfamilies

A spoke is a triple containing its center and a pair of other points. Three spokes at a center have six other points, called their rim. F consists of a three-spoke star and two disjoint triples partitioning the rim. Q consists of three spokes at each of two centers on a common rim. The two matchings of the rim in Q are edge-disjoint by linearity, hence alternate on one six-cycle. At a center of degree four each choice of three spokes matters.

Here is a direct proof of both exclusions. For each triple sum its three values and equate the sum to three times its middle. In either pattern the distinct middles omit exactly two labels, forming a set R.

* In F, double the two triples that partition the rim. Keep each spoke once. Every label now has weighted incidence three. Summing the equations shows that the two middles of the doubled triples have the same sum as R.
* In Q, if a hub is a middle, double the three spokes at that hub. All incidences are three except the chosen hub's six. One of the three extra middle terms cancels the extra hub, leaving the sum of the other two equal to the sum of R.
* In the remaining Q case every rim point is a middle once. Direct each rim edge towards its middle. Every rim vertex has indegree one, so the cycle is consistently directed. Across an edge belonging to a hub h the next point equals (x+h)/2. Two consecutive steps starting at alternate edges give the same affine map with slope 1/4. Its third iterate fixes the starting point. An affine map with this slope and its third iterate have the same unique fixed point. This would repeat a rim value after two steps.

The two sum equalities each involve four different labels and contradict admissibility. The proof uses only the indicated triples. Additional incidences cannot undo the contradiction. The short check also verifies the archived integer identities for all 54 and 95 injective choices of middles.

### Imported support inequality

For any finite linear family of triples with no F or Q and satisfying the gap condition, use Liu's ordinary result

    9τ ≤ 3v+m.

Here v is the actual support size. The hypotheses persist in subfamilies. In an abstract application one can inject the labels into an infinite ambient type, for instance the natural numbers. There is no need to realize the auxiliary family on a line. This stronger support statement matters for identifications, deletions and equality. The rounded five-ninths lower bound alone gives 18 at this order.

Suppose some admissible set has no distinct-distance 19-subset. Then

    126 ≤ 9τ ≤ 3v+m ≤ 4v−2 ≤ 126.

Thus v=32, m=30 and τ=14. Nonempty components have disjoint supports and each costs two spare labels, so the family is connected. Removing any edge lowers the upper bound on 9τ strictly. It lowers τ by at most one by paying a point on the missing edge. Every edge is therefore critical.

## 3. Degrees

Two routes to the interval [2,4] are available. One is concise given the v3 manuscript results. The second uses the ordinary support inequality alone as its external mathematical input and requires additional finite work. They supply the same hypothesis for Section 4.

### The manuscript route

This connected critical ordinary system is a piece with potential P=9τ−2v−2m=2. For any of the three scoring block types the seven interior points admit an interior-only three-cover of the block containing any one prescribed interior point. The finite check gives 8, 7 and 9 possible interior covers, collectively realizing all 21 requests across the three shapes. If there were at most one extra interior incidence, prescribe its point when present. Deleting the interior and every edge meeting it leaves support at most 25 and at most 23 edges by the gap condition. Its cover costs at most ten since 3·25+23<9·11. The three interior choices would give a 13-cover of E. Thus the score L is zero.

With 2P−L=4, Proposition 4 gives pair compatibility. Any two points occur together in a minimum cover. A leaf would be redundant in a minimum that also contained another point of its only triple. This proves minimum degree two. Lemma 6 excludes a block with two extra incidences. Its exceptional ordinary piece has 14 points and 12 edges. The lemma explicitly includes the pair-compatible situation. Proper reductions have the required induction results from the completed proposition on smaller admissible pieces. The system is linear with no singleton edges, ordinary deletion is hereditary, and all blocks have more than two extra incidences. The general degree hypotheses of Section 6 of the manuscript therefore apply to each point. Lemma 7 gives degree at most four. The separate argument for degree five at potential two is essential. Potential at least three would be needed for the stronger bound three. No step calls this system a first failure.

### The support-only route

The following is a map of the additional proof, with the separating-star count, its inductions and the finite prescriptions detailed in the transfer audit and the handoff's challenge-degree/REDUCTION.md, Sections 1–4.

Set s=3v+m−9τ. A tight family has s=0. Call a linear family eligible if it has the gap and avoids F and Q. Eligible families can be glued along two points if their pair is nonadjacent on at least one side. A mixed subfamily loses at most two support points. No F or Q spans such a join, because every nontrivial partition of either pattern's triples shares at least three labels. For F, splitting its two rim triples gives one shared endpoint per spoke. Keeping the rim triples together gives the two endpoints of each opposite spoke, plus the common center if needed. In Q color the rim edges by their part of the partition. There are at least two color transitions, giving two shared rim vertices. If one hub is split then it is a third shared label. Otherwise the partition separates the two matchings, sharing all six rim vertices.

A tight family H cannot have a leaf u on {u,a,b}. Its one-edge deletion A costs τ(H)−1. Both a and b remain in the support. Otherwise the edge is an isolated component with positive slack, or has two leaves and one attachment. In the latter case a cover after deleting another edge through that attachment can be chosen to hit the leaf edge there, contradicting criticality. Every optimum of A avoids a and b. Glue them to u and a in a fresh copy of H. The pair in A is nonadjacent. Selecting one common point costs an extra point in A and selecting both costs one extra on each side, since u would be redundant beside a. The union thus costs at least τ(A)+τ(H). Yet s(A)=5 and the join loses six units of 3v+m. This contradicts Liu's bound.

For a connected critical component with cover number t put e=m−2t+1. Delete a star. The price drops to t−1 by criticality and because the center can pay for the whole star. Prune to a minimal subfamily of that price. If k edges in total and 1+r points disappear and p components remain, the strict neighbor argument gives p≤k−1. In fact any j≥1 components touch at least j+1 omitted edges. Otherwise take a minimal violating group. Its incident omitted edges can be matched into distinct components of the group by Hall's criterion, since a smaller deficient subcollection of edges would leave a smaller violating group. Every point of a critical component lies in some optimum. Delete just one edge incident to this group among the omitted edges. By criticality an optimum of size t−1 exists, all its points used up by the pruned components. Every omitted edge outside the group’s neighborhood is therefore met by the other components. We may change the group’s optima to pay its incident edges along the matching. This would cover the entire family with t−1 points. The strict neighbor inequality gives e≥0 by induction and

    ∑ eᵢ = e+p+1−k,       ∑ sᵢ = s+6−k−3r.

The next nontrivial step is strictness s≥1 when e=0. For a smallest tight exception 3v=7t+1, so t≡2 modulo 3. The case t=2 would require three linear triples on five labels, impossible. At t≥5 some point has degree at least three. Every deletion at such a point has p=k−1≤∑sᵢ=6−k−3r by the displayed identities and smaller cases. Thus k=3, r=0 and p=2. All q high points are cubic, giving q≥3m−2v=(4t−11)/3. The separating-star count m≥2q+3 gives q≤t−2, hence t≤5. The only remaining nontrivial parameters are (t,m,v)=(5,9,12). Each of its three high points must detach a single triple. The three detached triples use only degree-two points, are distinct and disjoint, and force the three stars to be disjoint from one another. This requires more than nine triples. In this step the separating-star count concerns triangles in the intersection graph of triples. Splitting recursively at these triangles gives q+1 bags with total size m+3q. A bag of tree degree h has at least h+3 nodes, by direct union counts for h≤3 and the incidence bound 3|bag|≥5h otherwise. The transfer audit checks why unprocessed separators and their contacts persist under this operation.

On a connected critical component g=3v+2m−11τ=e+s−1≥0. Pruning any family without reducing its price and summing the component bounds gives the same inequality. At equality all components are critical and have (e,s)=(0,1) or (1,0). The additional classification in audit/transfer/TRANSFER.md, “Strictness and the small excess-zero types”, restricts the former to t=1,4,7, written I,D,J respectively. The latter have m=2t, v=7t/3, t a multiple of three at least six, written Kₜ. Here Kₜ denotes a connected family and does not denote a complete graph. Two sites touching at least three triples between them are jointly available in an optimum of a g=0 family. Deleting both would otherwise leave g≤11−6−6<0.

Deleting a point of degree d in a critical family gives g'≤g+8−2d. At order 32 we have g=2 so d≤5. A degree-five point forces equality after deletion, with (t,m,v)=(13,25,31). The residual must be I+K₆+K₆, J+K₆, D+K₉ or I+K₁₂. The components share no sites. The five missing links are disjoint pairs of old labels with a new common center. Taking the links by optima on the components would cost only 13. The prescription checks on D,J,K₆, with 5, 10 and 9 eligible types respectively, handle the first two partitions. They also rule out quartic vertices in a connected K₉ or K₁₂, by considering the four links at that vertex. Internal pairs must be nonadjacent and adding both links must avoid F and Q. The sites requested alongside them are distinct and disjoint from those pairs. The finite lemma guarantees a specified number of sites among a set, with each pair met by at least one endpoint. It does not allow arbitrary stronger prescriptions.

The last two partitions would now require a connected subcubic family with (v,m,t) either (21,18,9) or (28,24,12), with respectively 12 or 16 cubic points and all other degrees two. The connected-component tests address these two exact sectors. Disconnected unions of two subcubic K₆ types at the second order supply three positive controls and cannot be counted as connected examples. See the transfer dossier for exact computational scope. No premise about first failure, arithmetic realizability of glued copies or a stronger degree conclusion is used in this route.

## 4. The graphs left by a packing

A **packing of centers** means points no two of which occur on the same triple. The deleted stars therefore remove disjoint sets of triples. This use of independence is distinct from a set merely containing no whole triple.

First take a maximum packing of degree-four points if any. After deleting it with its incident triples the remaining degrees are at most three, since an unchanged degree-four point would enlarge the packing. The case of at least one such center has its own search in Section 6. If the degree-four case is excluded, 3m=90 gives 26 degree-three and six degree-two labels.

In the latter case form the adjacency graph on the 26 cubic labels. No nonempty induced subgraph has minimum degree six. Otherwise all six neighbors of each of its vertices would lie there. Every incident triple would be internal. The number of these triples would equal the number of vertices, violating the gap. Successively remove a vertex with at most five remaining neighbors and color in reverse order with six colors. A color class has size at least five. Nine independent cubic points cover 27 triples and leave only three to pay for singly. Hence the largest packing size h in this case is 5, 6, 7 or 8.

### Subcubic residuals

In any subcubic family on n available labels with m triples requiring at least t points, delete a maximum packing of k cubic labels. The result K has M=m−3k triples on V=n−k available labels including isolates. Its maximum degree is two. Build a dual graph with a vertex for each triple and an edge for each degree-two label. Linearity and the size of the triples make it a simple graph of maximum degree at most three. If e counts its edges, K has e shared points D, 3M−2e private leaves L and z=V−3M+e isolated points Z. This construction also recovers K from the graph up to a permutation, with neither connectedness nor full support required.

Write ν for maximum matching size. Matched pairs can be covered at their intersections and the rest singly. Conversely assigning each triple to a point covering it gives at most ν double assignments. The same reasoning works on every subset of the triples. Thus

    τ(K) = M−ν,      e ≥ 3M−V,      ν ≤ c = M−t+k.

In the case without degree four take (n,m,t)=(32,30,14) and k=h.

| h | M | V | Edge floor | c | Classes | Labeled graphs |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 15 | 27 | 18 | 6 | 18,950 | 6,845,208,481,936,825 |
| 6 | 12 | 26 | 10 | 4 | 1,532 | 80,961,407,659 |
| 7 | 9 | 25 | 2 | 2 | 33 | 204,414 |
| 8 | 6 | 24 | −6 | 0 | 1 | 1 |

### Why the lists suffice

One induction deletes a minimum-degree vertex. Restore it in every possible degree j from zero to three. Require every old vertex of degree j−1 to be a neighbor, no old vertex of smaller degree to exist, and choose remaining neighbors among nonsaturated vertices. Ties for minimum degree are allowed. The floor on parent edges can always be relaxed by three. A sharper safe floor at order a with required edge count l≥0 is l−min(3,⌊2l/a⌋), since the corresponding function of the actual count is nondecreasing for a≥2. Matching size cannot increase on deletion. To test it, fix a vertex and either omit it or include each possible incident edge in turn and remove both endpoints. Duplicates may be discarded only after a checked graph isomorphism. These are the vertex augmentation arguments for dual/dual.cpp and high/release/dual.cpp.

A second argument predicts weights of each layer for h=5 through 8. Every valid child has a unique parent on deleting the fixed last label. For a parent with matching number ν, let F consist of the vertices of degree below three. Let B⊆F consist of those whose deletion reduces ν. Adding a new vertex with j neighbors in F increases ν precisely when one of them lies outside B. Indeed a maximum matching can leave that neighbor free. Conversely deleting the new edge from an enlarged matching supplies such a matching. A class of weight w contributes w·C(|B|,j) labeled graphs at the old matching number and w·(C(|F|,j)−C(|B|,j)) at the next, subject to the new floor and cap. The weaker floor 3a−32+h at order a ensures every fixed-label parent is present, since deleting an arbitrary vertex loses at most three edges. Do not assume this arbitrary vertex had minimum degree when deriving the floor. Start with the labeled one-vertex graph.

The weight is a! divided by the automorphism count. In dual/audit.cpp, refinement by counts into ordered cells never changes their old order. Individualizing every possible first vertex of the first nonsingleton cell reaches discrete adjacency matrices. Distinct leaves have distinct orders, since the first differing individualizations permanently fix different first vertices in a cell. Relabeling transports this tree, and equal matrices give an explicit relabeling. The multiplicity of a least matrix equals the number of automorphisms, by comparing all achieving orders with one fixed such order. Its uniqueness across classes must also be tested. Using two bits per cell suffices for counts at most three, hence at most 30 bits below the old cell tag at bit 32. The largest factorial needed is 15!, the matching arrays use at most 15 index bits, and the product plus accumulation is guarded against unsigned 64-bit overflow.

Native checks add a direct bijection recursion, the barrier construction below and a complete literal set check at order nine. The last check builds increasing edge lists and permits an edge only if it respects the degree cap and intersects at least one edge of every existing pair of disjoint edges. This prevents exactly the creation of a matching of size three. Retain graphs with at least two edges. Generate every labeled graph of each supplied class using adjacent transpositions, and require the resulting sets to be pairwise disjoint and to have exactly the computed union. Substituting class 17 for class 10 keeps the total mass and the displayed rank parameters but fails the test. A sum without uniqueness is insufficient.

### A second enumeration and a sharp numerical bound

For every dimension considered here d=M−2c≥2. We give the needed matching barrier argument to specify the dependency precisely. If ν≤c, add d−2 mutually adjacent universal vertices. The resulting even graph has no perfect matching, since that would use at least c+1 old edges. Complete the new graph to an edge-maximal one still lacking a perfect matching. Its nonuniversal vertices induce disjoint cliques. Indeed, otherwise they have an induced path a,b,c′ and b has a nonneighbor f. Adding ac′ or bf separately must give a perfect matching using the added edge. Superpose the two matchings. Their exceptional edges must lie on the same alternating cycle, or choosing the other matching on each affected cycle avoids both. Removing both exceptional edges from their shared cycle gives two even-length paths. Match b to the endpoint a or c′ on the opposite path. Pair the remaining vertices successively on each path. This again avoids both added edges, a contradiction.

If the set U of universal vertices could absorb one vertex of every odd clique component, all remaining vertices could be paired within cliques and U. Parity thus forces at least |U|+2 odd components outside U. Reverting extra edges cannot decrease this number. Removing U erases all d−2 auxiliary vertices, so the original graph has a set of s vertices whose deletion leaves at least s+d odd components. In particular, for component sizes aᵢ,

    s + ∑⌊aᵢ/2⌋ ≤ c.

Charged edges incident to the deleted set number at most 3s. A component contributes at most 3⌊aᵢ/2⌋ internal edges, with one extra possible only at odd order at least five, by simplicity and the degree bound. Each bonus consumes five vertices and two units in the displayed sum. Therefore

    e ≤ 3c + min(⌊M/5⌋,⌊c/2⌋).

The graph bound is attained for all 17 nominal dimensions. Its maximum still misses the required floor at (2,1) by 27<28 and at (3,0) by 24<25. These examples certify a graph bound only.

For enumeration choose a barrier of maximum s. An even component would allow deleting one more vertex and creating at least one more odd component, so all remaining components are odd. Conversely a barrier with at least s+d odd components certifies ν≤c, since at least d of them must leave an unmatched vertex. If L=max(0,3M−V−3c), at least L components must have order at least five. An individual component thus has order at most M−(d−1)−4 max(0,L−1). Generate connected subcubic graphs up to the resulting limit by adding a nonisolated vertex to a smaller connected graph. Removing a leaf of a spanning tree proves coverage. Take multisets of the odd components and add back s arbitrary vertices of degree at most three. This is the independent basis of high/release/barrier.cpp. It allows order at most eleven for the retained quartic dimensions. In the lead adaptation to h=5 through 8, only h=5 could need order thirteen. A component of order thirteen there requires s=0 and two singleton components, so needs at least 18 edges and its order-twelve parent at least 15. These facts justify the two high-order generation thresholds in audit/lead/dual-recheck.py.

## 5. Common rules for restoring stars

One row for a cubic center comprises three disjoint unordered pairs of old labels. Joined to the new center they give its star. A degree-four center similarly needs four pairs. A pair cannot recur in another triple, and each label has a final degree cap. The packing centers can be named in restoration order. All tests below are necessary for the representation of a particular putative completion, allowing a change of representative as specified.

### Cover prices

Call the minimum cover size the price. When restoring k centers in a problem with required price t, a prefix P containing q restored centers has price at least T=t−k+q. Otherwise paying all remaining centers suffices. This applies to every subset of the restored rows in any order. The new requirement τ(P∪star)≥T+1 fails exactly when a cover of P with at most T points can meet every pair of the star. A cover using the new center would already cover P with at most T−1. An exclusion persists when other centers are inserted first, since they can be paid.

For an edge subset compute the price and the **union** of all optimal sets. Both are zero on the empty set. Branch on each label of a fixed remaining edge, deleting all edges it hits. Add one and the chosen label to the result. Take the least price and union all tied masks. Every optimum contains some chosen label and must then restrict to an optimum of the remaining edges. For a cubic row prescribe endpoints of two different pairs. If the remaining price exceeds T−2 the prescription fails. Equality requires an endpoint of the third pair in the returned union. A price below T−2 would permit paying any third endpoint. At a valid prefix the latter case is impossible. Reject the last pair if **either** endpoint is in the union of the four forbidden sets from the first two pairs. A sorted enumeration by lower endpoints, with each upper endpoint strictly larger, is unique.

Memo reuse needs equality of the actual edge mask and the generation of the greatest selected edge slot. On append, every slot of the new star receives a new generation. If any earlier edge changes, every later queried slot must also be newly installed before use. Higher incidences disappear on intersection with the requested mask. Base-only tables never change within one fixed dual instance. Row pair tables are local to their prefix. Hash collisions can evict an entry. They cannot make an unchecked hit valid. Assertions on advancing the counter are part of the program and must execute. The review tests the build and injects a wrap. More detailed integer checks appear in the scope ledger.

### Exchange and structural witnesses

The following exchange and forced-link rules concern a maximum-cardinality cubic packing in the subcubic problem under study. In Section 6 this is G, after deletion of the quartic packing. A point saturated at three has its complete star in this subcubic problem, even when it can receive further links at the later quartic stage. Quartic exchanges use their own packing and degree cap. For an independent set U of saturated old cubic points, let J consist of packing centers they currently meet. All other packing centers, including uninstalled ones, can be retained. More selected points than touched centers contradict maximum size. At equality the alternative residual is precisely the base plus the rows in J, deleting every triple touching U. A remaining cubic point enlarges the packing. Otherwise use its own score and matching price. The number of available labels is unchanged, including isolates. An improving exchange contradicts the chosen representative. A missed opportunity to reject here only enlarges the search. An asserted improvement must be correct.

A shared base label of degree two promoted by a cubic row touches only the new center among the cubic packing centers. Any two must be adjacent, or both could replace it. If nonadjacent in the base, they must be actual partners. No later edge can make them adjacent. This explains the forced pairs before installing a row.

A selected rim partition or two equal rims give the literal F or Q of Section 2. At degree four enumerate all four three-spoke choices. To test the gap, fix any one edge f. Try matching every other edge to a distinct label outside f. Failure supplies a subset of edges with fewer outside neighbors than its size. Adjoining f gives a violating set. Conversely a successful matching for each f proves the gap on every nonempty subfamily by choosing f inside it. Actual failures are checked by counting the union on the indicated subset. Another exact method used in this review gives each chosen edge benefit one and each label cost one, with infinite-capacity implications from a chosen edge to all its labels. Force a seed edge on the source side and take the minimum cut over seeds. For m triples the cut value minus m is exactly the minimum of support minus cardinality over nonempty subfamilies. Capacities exceeding all finite choices implement infinity here.

### Order, orbits and omitted children

At any node the domain must contain every still-needed row for at least one representative of each completion assigned to that node. It can include extra rows. Filtering by a permanent contradiction preserves this property. A next-row rule need only ensure that **some** row of every such completion is eligible.

A verified permutation fixes all installed packing centers, preserves the prefix and sends the current domain to itself. It therefore transports a completion. Form orbits on the entire domain, listing orbits with at least one eligible row in order of their first eligible row. For a completion choose the earliest such orbit that the completion meets, even if it meets it **only at an ineligible row**. Send that member to the eligible leader by a product of the verified permutations. Earlier orbits remain empty. Install the leader, keeping the rest of its orbit, all later orbits, and all orbits containing no eligible row. This proves the induction without assuming pressure is invariant under the permutations. Keeping only one row of each orbit for the suffix could lose a completion.

Child stabilizers must fix the selected row as well as the prefix. Verified products of parent generators preserve discarded orbits and the chosen block. Intrinsic filtering preserves the remaining action. Truncating a set of verified generators can only split orbits. When no action is used, retain untried rows and drop earlier tried leaders. In the source a marker of all one bits always intersects a saturated label by the time it is used. Before marking, reusing the current row would repeat its pairs. Every omission still requires a legal earlier representative or a valid contradiction.

## 6. Excluding degree four

Choose a largest packing S of degree-four points. Among ties maximize in succession the isolates, leaves and unordered leaf pairs on triples in the residual G. Write b=|S|. Deleting j of them leaves 30−4j triples at price at least 14−j. Even paying for each triple separately shows b≤5. With i further isolates Liu gives

    9(14−j) ≤ 3(32−j−i)+30−4j,    hence 3i≤2j.

The residual after one deletion uses all remaining labels, costs 13, and admits each label in some optimum. Indeed deleting that label as well leaves at most 30 labels and at most 26 triples, so costs at most 12. Add the prescribed label back. This availability rule is specific to a single deletion. For b≤4 the upper bound on the price of G rounds down to t=14−b. For b=5 ten triples on 27 labels must intersect somewhere, giving the required price nine.

The subcubic G has n=32−b labels, m=30−4b triples. Choose a maximum packing of k of its cubic points. Among ties maximize isolates in K, then **minimize** τ(K), then maximize the number of pairs of leaves on triples of K. This is a second ranking. At least 3m−2n labels in G are cubic and the packing dominates the cubic graph of maximum degree six. Paying the packing and the remaining triples individually gives the other bound. Thus

    max(0,⌈(3m−2n)/7⌉) ≤ k ≤ ⌊(m−t)/2⌋.

Here are all nominal choices. Each row gives M, the edge floor, matching cap and sharp graph ceiling from Section 4. A dash marks the two dimensions eliminated by the ceiling. Counts and terminal claims in these tables are the finite evidence to be checked, distinct from the mathematical derivation of the bounds.

| b | k | M | Floor | Cap | Ceiling | Dual classes | Subcubic types |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 17 | 23 | 7 | 24 | 414 | 0 |
| 1 | 4 | 14 | 15 | 5 | 17 | 2,686 | 71 |
| 1 | 5 | 11 | 7 | 3 | 10 | 191 | 12,702 |
| 1 | 6 | 8 | −1 | 1 | 3 | 5 | 34,756 |
| 2 | 1 | 19 | 28 | 8 | 27 | — | — |
| 2 | 2 | 16 | 20 | 6 | 21 | 68 | 10 |
| 2 | 3 | 13 | 12 | 4 | 14 | 391 | 2,643 |
| 2 | 4 | 10 | 4 | 2 | 7 | 27 | 31,429 |
| 2 | 5 | 7 | −4 | 0 | 0 | 1 | 4,427 |
| 3 | 0 | 18 | 25 | 7 | 24 | — | — |
| 3 | 1 | 15 | 17 | 5 | 17 | 8 | 7 |
| 3 | 2 | 12 | 9 | 3 | 10 | 61 | 714 |
| 3 | 3 | 9 | 1 | 1 | 3 | 4 | 3,140 |
| 4 | 0 | 14 | 14 | 4 | 14 | 1 | 1 |
| 4 | 1 | 11 | 6 | 2 | 7 | 11 | 79 |
| 4 | 2 | 8 | −2 | 0 | 0 | 1 | 92 |
| 5 | 0 | 10 | 3 | 1 | 3 | 2 | 2 |

The two exclusions have margins of one. They need the simplicity premise. With parallel edges one can take four triangles with one edge doubled in each and three separate pairs with three edges each. This has 18 vertices, 25 edges and matching number seven. Adding a vertex joined to the degree-two vertices of three different triangles gives 19 vertices, 28 edges and matching number eight. Such graphs are impossible duals by linearity. At cap one the nonisolated part must be empty, a star on one through three edges or a triangle. Once two edges meet, every further edge must go through their common vertex or join their other endpoints, the latter forcing a triangle. This explains the five inputs at (1,6) including the empty graph, and the two at (5,0) after the floor.

### From K to G

Restore the cubic packing by Section 5. If k is positive the total degree deficit from three in G is Δ=3(n−m). At least |D|−Δ shared labels must be used. When positive this guarantees a first row using at least ⌈(|D|−Δ)/k⌉. Otherwise a first row uses at most ⌊3|Z|/k⌋ isolates. The first orbits are ordered accordingly. With r rows left in a distinct domain of size N, if i occurs in f rows and has current degree a, its further visits x satisfy

    max(0,r−N+f) ≤ x ≤ min(3−a,r,f).

There must be 6r visits altogether. A chosen subset of labels has a row using at most the floor of the sum of its upper capacities divided by r. In the one-deletion case every remaining isolate must be touched, giving both a required individual hit and an averaging bound on total hits. In high/release/cubic.cpp the internal permutations are checked on the whole current domain and eligibility, so the Section 5 proof applies directly. No cubic restoration is necessary at k=0.

Exchanges use the cubic ranking above. If the original price equals the mandatory minimum, an equal-support exchange cannot lower it in a feasible completion. A price test omitted when the later tie statistic cannot improve therefore loses no valid completion. A decision that *does* reject still needs an improvement or separate cover argument. Enforce the isolate bound, gap, pattern exclusions and the single-deletion availability statement where applicable. A surviving G may be mapped to another by a permutation of all its labels that sends its triples bijectively onto the other triple set. The cubic marking is no longer needed. All high restorations use the whole system. Hash agreement is insufficient for a merge. Failure to find a bijection can only leave extra types.

At (1,5) and (1,6) the alternative pricing program in this review removes the original cache and lazy prescription calculation. Its respective 81,730 and 309,951 records before merging map by complete point permutations to the 12,702 and 34,756 retained types. Each of their 51,217 and 140,076 optimal marked orbits is represented. All retained types in these two rows are distinguished by elementary invariants. Some distinct types have isomorphic triple intersection graphs, so testing just that graph would be inadequate. See audit/lead/Type-maps.md. Record-level tests cannot exclude an entirely absent unmarked graph.

### High restorations and unmarked prefixes

With q restored degree-four stars and r=b−q left, the independence number of the current degree-four points must be exactly q. Those q points are available. Any larger set would persist and could be combined with all remaining centers, since no high point can gain an incidence. Moreover the best deletion score over all independent q-sets of these high points must equal the original score of G. Each such set can be completed by the r future centers, and deleting them recovers precisely the current deletion. The q installed centers attain the old score. This proves the score is intrinsic to the unmarked prefix at fixed (b,q), and justifies merging by a checked permutation. Multiplying the first component by 33 before adding the second, then by 100 before adding the third, preserves lexicographic order since at most 32 leaves and 90 pairs can occur. The value cannot decrease on adjoining a star. A higher value disproves this packing choice. On the very first star old cubic endpoints promoted to degree four must form a clique. With no such promotion only the new center is added to the high points.

An isolate needs two contacts, a leaf one, and only 8r slots remain. For r=1 isolates are impossible and every leaf is mandatory. For r=2 every isolate must occur in both stars. If r≥3 and there is a deficient label, choose one and require the next star to use it. Some star must, and their order is free. Two different choices can give different one-step lists without invalidating this argument.

Four disjoint pairs must escape all 16 endpoint choices at price T=14−r. For any set of distinct prescribed labels Y the condition is |Y|+τ(P avoiding Y)≤T, where the residual consists of all triples avoiding Y. If τ(P)>T no prescription fits. Otherwise prices add across connected components, and every component must fit its part of the prescription in one of its own optima. For a triple split across components first verify that the triple itself is possible. A candidate fourth label occurs in a component containing at most two of that triple, so some pair of the original three includes all its local companions. Testing the fourth label with each pair is then sufficient. For a triple in one component use the direct deletion calculation in that component. One cannot infer general joint availability from individual tests.

Order lower endpoints a<b′<c<d. They must themselves fail the prescription. Choose partners backwards, always larger than their respective lower endpoints and avoiding occupied labels and old adjacencies. For the last partner rule out joint availability with a,b′,c. For the next partner use a,b′ and either endpoint from the last pair. Continue with four and eight alternatives. This visits the 1+1+2+4+8 choices, indexed by the first pair taking its upper endpoint. The smallest lower endpoint cannot exceed the least obligatory label. Capacity and mandatory tests use the slots still free.

Store verified prefix symmetries preserving the required labels. If a generator gives a strictly smaller star, that star need not be an orbit representative. A global least key in each finite orbit survives. On success the full generated orbit must be expanded. When at least three stars remain, isomorphic child prefixes need only one representative. When two remain, keep **all** individual images after their leader. A new F or Q must be checked on actual spokes including all choices at quartic centers. In the incremental F test, a new triple partitioning an old rim would contain a new point outside the rim unless the rim itself changed.

### Last two stars

Both stars must pass singly in either order. Move a member of the earlier represented group to its leader. Its partner remains a distinct row in the same or a later group. So try every leader with each later row, including the remainder of its own group. Cover every leaf, avoid repeated pairs, and do not use a current cubic label twice. No cover of price at most T+1 can pay either center, since the other single star already raised the required price to T+1.

For a choice A of four endpoints in one star let M(A) be the uncovered triple mask of the old prefix. Omit A only if 4+τ(M(A))>T+1. For each pair of remaining choices test

    |A∪B| + τ(M(A)∩M(B)) ≤ T+1.

Every affordable cover yields such choices and conversely the residual optimum extends their union. Counting eight for shared choices can be wrong. A cheap solution contradicts the target price. Otherwise F, Q or the gap must rule out this candidate.

The released high search takes 47,529, 38,509, 3,861, 172 and 2 subcubic records at b=1 through 5 respectively, totaling 90,073. The last-pair parent counts for b=2 through 5 are 38,509, 53,979, 30,360 and 5,352. The joint tests have the following results.

| b | Legal pairs | No cheap cover | Also past F and Q | Past gap |
|---:|---:|---:|---:|---:|
| 2 | 18,414,269 | 1,025,766 | 260,690 | 0 |
| 3 | 32,361,014 | 1,730,019 | 337,245 | 0 |
| 4 | 25,721,619 | 1,262,810 | 264,132 | 0 |
| 5 | 5,510,496 | 242,624 | 45,743 | 0 |

For b=1, 8,020,401 single stars give 1,724,593 past F and Q, all failing the gap. The 907,810 post-pattern pairs give 2,632,403 final obstructions in total. This total says nothing by itself about earlier omissions. The separate native audits of early cutoffs, folds, exchanges, mandatory labels, raw domains, merges and actual partner decisions are essential to the assessment.

At most 28 old points are needed for cubic reconstruction, so at most 15·C(28,6)=5,651,100 raw rows. For i<j the unordered index j(j−1)/2+i is at most 495 even on 32 labels. Three 9-bit codes fit in 27 bits, four in 36. Point and triple masks need 32 and 30 bits with a separate case for the full 32-bit mask. At most 128 three-spoke rims can occur. The implementation audit uses final high/release sources. The earlier experimental snapshots carry no evidentiary weight here.

## 7. Restoring five, six or seven cubic centers

### Five

Among maximum packings maximize z and then minimize successively the number of dual components, triangles, isolated vertices and degree-one vertices. Dual isolated vertices represent triples and differ from isolated old labels. Here |D|=18+z, |L|=9−2z. Six labels have final degree two. Thus at least 12+z distinct shared labels must be used. Sort the rows by decreasing shared load, breaking ties by a fixed order. With r positions left, p already used and next load a, the condition ra≥12+z−p is necessary. It applies only in the current position. A roster previously unnecessary must be generated afresh and filtered through the earlier chosen rows when it first becomes relevant.

Apply the forced-pair condition of Section 5. When z=0 any K-leaf adjacent to a newly promoted D point must occur on this row. Otherwise exchange that point for the new center. The leaf loses its only base edge and occurs in no retained row, improving z. This need not be assumed as a generator condition. The second implementation omits it. The lead’s wider traversal also omits it, choosing a six-set at fixed shared load, then pairing its highest unpaired label recursively. The traversal generates each load on first use. It rebuilds the first-row compatibility lists for every first row, then checks all remaining installed rows and the whole prefix. Although the loop tries alternative loads in increasing order, the loads along a path are nonincreasing. For a local high-load gap test reject only on the literal union, including the tested K edges and three new edges.

Pair and multirow checks work on any subset of q installed rows. A currently saturated independent q-set can replace these q centers alongside the unbuilt centers. No future star meets the set. A larger packing or better deletion score is impossible. Every affordable cover is obtained by choosing earlier centers or endpoints of links, supplementing from the remaining base, charging common points once. A cover paying the newest center would already disprove the preceding prefix. Tabulated pairs must identify the actual base and rows. Comparison fingerprints are diagnostics only.

The two full programs, h5/exclude.cpp and h5/check.cpp, order and filter the rows differently. The five positive depth counts are 1,389,309, 3,391,889, 2,530,426, 64,304 and 454. These are occurrences. All 454 come from ten bases and have price 14. The supplied witnesses comprise 42 sets of eight triples on eight labels, 338 of ten on eleven and 74 of eleven on eleven. Deleting one triple from the last group leaves a violation of size ten. In the first group even seven of the eight suffice. The independent decoder gives explicit subsets and checks the degree, linearity and minimum cover conditions. No terminal survives the gap. The printed witnesses certify the terminal step only.

### Six and seven

For a maximum packing write s for the number of unordered pairs of leaves on a base triple, summed over all triples. At h=6 maximize (z,s,−τ(K)) lexicographically. At h=7 first maximize

    100z+100+s       for z≤2,
    600−10s          for z=3,
    800−10s          for z=4,
    0                for z≥5,

then minimize the price. An extremum exists for each prospective finite counterexample. The order must be held fixed for its whole sector. In particular a lexicographic rule on z and s in the seven-center sector can reverse the required comparison.

An observation simplifies one obligation. For the nine-vertex dual, s=27−4e+∑C(deg(x),2), obtained by expanding C(3−deg(x),2) per vertex. Price eight means matching number one. With e≥2, this gives two incident edges, a three-edge star or a triangle. The scores are 120 or 218. At the same e, matching number two gives strictly fewer incident pairs and hence a different score. Larger e gives z≥2 and a rank at least 300 or zero, since s≤27−2e. Cases with price below seven already give a 13-cover. Consequently a cheaper equal-rank exchange cannot be needed to separate any two eligible seven-center residuals. This observation does not apply to h=6. Seven of the 1,532 six-center graphs have price nine. The separate native matching and tied-price checks cover these cases explicitly.

There is also a sharp check on the largest H7 score. Only z=4 could attain more than 600. In this case e=6. On the six edges of the dual draw adjacency for disjointness. A triangle would give a matching of three. The degree sum at the ends of each adjacency is at most six, so the sum of the degree squares is at most six times the number of adjacencies. By Cauchy–Schwarz there are at most nine. Thus at least six pairs of dual edges meet and s≥27−24+6=9. The highest possible score is 710. Equality forces all degrees three in the disjointness graph, hence the complete bipartite graph with parts of size three. Each side represents three pairwise intersecting dual edges, either a triangle or a three-edge star, disjoint from the other side. The three types, with unused dual vertices appended, are lines 5, 24 and 25. On any of these a higher score or cheaper tie without a residual cubic would give a cheap cover. This gives a check on which exchanges can actually end a prefix. See audit/seven/PROOF.md and rank710.py for the numerical controls. A separate Burnside count from the abstract shapes recovers 19, 83 and 69 eligible orbits respectively and all 548,010 retained rows across the three bases. See audit/lead/Burnside.md for this calculation and audit/seven for the separate hand counts.

All rows in a completion must pass as singletons. After structural and cover checks, the first row can be chosen as follows. At least |D|−6 shared labels are used in total. If positive, some row carries at least ⌈(|D|−6)/h⌉. Otherwise some row uses at most ⌊3z/h⌋ isolates. The assigned orbits in the first plan include a representative of every eligible orbit, retaining its partners as in Section 5.

With r rows still to install from N candidates, a nonsaturated point of current degree a and frequency f has a visit count x subject to

    max(2−a, r−N+f) ≤ x ≤ min(3−a,r,f).

It occurs once per row at most. There are only N−f rows omitting it. Reject N<r, any empty interval, or an impossible sum 6r. A positive lower limit gives a necessary hit, an upper limit below r a necessary miss. For any disjoint positive and negative subsets of labels, assign weights +1, −1 and 0. Denote the corresponding group lower and upper totals by L and U with subscripts. Then

    B = min(U₋,6r−L₊−L₀),      A = max(L₊,6r−B−U₀).

All negative visits total at most B and all positive visits at least A. Some row has signed weight at least ⌈(A−B)/r⌉. For a nonpositive numerator C++ division truncates towards zero, as required. For a positive numerator add r−1. A separate check starts every label at its lower limit, then fills the cheapest unfilled units first. Exchanging a higher-weight unit for a cheaper one proves this is the minimum of the integer interval relaxation. Only the truth of the selected predicate matters. Its selection heuristic and lack of symmetry do not affect the proof of Section 5.

On the final row, no unused label can remain, and all degree-one labels must be hit. With two rows left every zero-degree label must be on both. For h=7 choose a rare needed label if available. A valid pair has a carrier. Try the carrier first, taking the earlier carrier if both are. Its partner must supply all remaining deficits and avoid a second hit on a degree-two point touched by the first. When no special carrier is required use the earlier row first. Rejecting every earlier partner even if it is a noncarrier would be erroneous. Next test common links, price and the other obstructions. A rejection of the first row may preempt a later test because it is permanent. The independent unordered-pair calculation checks what was actually forwarded before this can happen.

In H7, comparisons through the next three choices give a concrete test. Every one of the 375,718 second entries has price nine. The 90,260 early exits have specific witnesses. On the remaining parents an independent calculation recovers the ordered 9,930,265 third entries and their suffix lengths. Direct tests of the entries check price ten and account for 3,684,307 early exits. For example, a strict gain in score can matter even if residual price rises. There are 4,564 recorded improvements from price seven to price eight, including the one-unit score gain in audit/lead/Third.md. The ordered fourth-domain test on slot zero of each of 24 and 25 and the full-depth interval ledger have more limited scopes. Neither a key nor a length alone shows that every required later partner is present.

The raw rosters contain at most 15·C(26,6)=3,453,450 or 15·C(25,6)=2,656,500 entries per base. Six ordered five-bit fields are injective. A table of twice those sizes rounded to a power of two needs at most 2²³ slots. The largest sums of observed depth visits across the respective entire runs are 45,570,986 and 351,976,513. Each visit installs one row, so even a single continuous counter is below 2³². The largest H7 line has 121,507,233 visits on base 24. Signed frequency calculations are bounded by 6N+2rN, even adding 12N of slack leaves the result below 2³¹. Every frequency sum within a group is at most 6N. The gain accumulator uses a wide signed product. Counters of scans, including 196,705,090,329 on line 25, require the actual wide type. In a test at the last safe increment line 32 succeeds and the next preload aborts. A disabled-assertion build is rejected.

All split jobs must refer to the same first plan. Root ordinals are zero-based half-open intervals. Require coverage exactly once from zero through its size. On combining split outputs subtract the inventory from each fragment and add it back once. Compare every non-time field, depths, root visits and the identity tested=structural+cheap+retained. An interrupted fragment cannot contribute. This is important for base 25 slots [1,2), [2,3), [3,4). A positive last-depth count can be followed by an exchange, forbidden pattern or gap failure. The required unexcluded count is zero.

## 8. Eight centers and the wider normalization

Six triples remain after deleting eight centers. If two meet, five points cover all six, and all centers together cost eight more. Thus K consists of six disjoint blocks on eighteen labels, leaving six isolated old labels Z. Each z∈Z is touched by two or three different centers. A center can link two Z labels.

For each pair in a row list the K blocks that can meet it. Three distinct representatives allow the six block payments to meet the whole row, saving its center. If a row avoids Z, each list has size two by linearity. Failure of distinct representatives forces all links between the same two blocks, forming F. With one z, the list sizes are 1,2,2. Failure forces the shape z–A, A–B, A–B for distinct blocks A,B, with distinct endpoints.

Two singleton rows cannot have the same z. Pay z and the other six centers. If their block pairs are disjoint, pay the remaining links by a point per block. If they share exactly one block the two pairs of endpoints there have a common member. Pay that endpoint and finish in each private block. Complete payment of all six blocks, giving a 13-cover. If they share both blocks, their six triples and those two blocks lie on at most nine labels, violating the gap.

These restrictions alone suffice for the initial incidence matrices. Repeated columns and small column unions are allowed. Sort the eight masks and remove duplicates under permutations of the six Z labels. A sorted prefix made smaller by a permutation cannot begin a least representative, since including more masks in the sorted image can only decrease its initial order statistics. Independently count labeled matrices by recording each column's degree and whether its singleton has occurred. Try each named nonempty mask, memoizing sorted successor states while counting each transition individually. Compare this with orbit weights, including permutations of equal rows in the stabilizer. The resulting 112,126,998,480 matrices have 6,639 classes. These include 4,146 classes outside the historical 2,493. No earlier deletion restriction is needed.

A first singleton may be named (0,18),(1,3),(2,4) by block and internal permutations. With a second one use z=19. Of 540 possibilities, 14 repeat links and 197 more fail price. The stabilizer of the first gives 13 orbits on the other 329. The permutations at this stage act on K only. Where there is one singleton start just with it, and with none start at the base. This gives 74,019 starts. There is no assumption that the previously targeted 60 representative trees cover this larger problem.

For each specified nonempty Z mask complete six endpoints from K and enumerate their 15 matchings. Before prefix filters, deleting internal pairs and distinct-representative hits leaves 540, 12,015, 8,136, 2,241, 270 and 15 rows per mask of respective sizes one to six. For distinct remaining centers retain individual domains. Test repeats, degree capacity and cover prices. Empty domains are impossible, as is an untouched K label with no future occurrence. There must be enough K positions to touch every such label. For each block an upper capacity is the sum of its maximum loads per domain. Another is one for each unsaturated point available somewhere plus one more for each degree-one point still available in at least two domains. Use the smaller bound per block. Their sum must suffice to fill the remaining K positions.

Choosing which center to fill next imposes no condition on its identity. Symmetry acts on K and fixes each center and Z. A permutation preserving the prefix takes a possible completion to another using the transported selected row. For any later domains obtained by earlier permanent filters, a row of that transported completion could not have failed those necessary tests. Extra rows may be kept. The selected domain is checked for actual row images. Each subsequent rejection must have a genuine structural or cover justification.

The wide traversal records 119,886,697 visits. After F and Q it reaches 227,810 full occurrences from 57 starts, all outside the historical matrix list. Their prices are 14. Literal witnesses give 221,122 violations of ten triples on eleven labels and 6,688 of seventeen on eighteen. Thus there are no unexcluded terminals. Rechecking each occurrence cannot detect a missing earlier branch by itself.

The additional native test excludes every one of the 74,019 normalized starts across the 6,639 matrices, counting overlapping proofs once. Another accounting begins with K itself. Its 465,817 requests enumerate the concrete initial placements and remaining matrices without assuming the historical list of second-singleton representatives. These routes share portions of the extension program. The second route is a test of the earlier representative choice. Each still requires the full matrix reduction and the correctness of every deletion it uses. The distinct decomposition of the 227,810 historical arrivals into 3,742 unmarked types is a check on what was reached. It cannot address an unvisited subcase.

### A local obstruction independent of the later H8 tree

No three center rows can have the very same two-element neighborhood {z,w} among the six unused labels. Retain only those stars and the six disjoint base triples. A cover of size eight here would suffice after paying the other five centers. A row whose links can be hit by three representatives of different base triples is immediately excluded, by paying for the other base triples and the two other centers.

There are six first rows up to relabeling of the base triples and their labels. When z,w are partners, the other two links on the base blocks are parallel, incident or disjoint. Otherwise write za, wb and cd. If a,b are in different blocks then cd must join these same two blocks, or three representatives would be available. If a,b share a block, cd touches that block or avoids it. Permuting blocks and points within blocks realizes the indicated equivalences. No reduction by symmetry is needed at the next two steps.

The self-contained enumeration in audit/eight/advanced/three.cpp tries all 12,015 candidates for the second row of each of these six cases. There are 2,550 retained ordered pairs. Of 30,638,250 third choices, 12,268,864 contradict incidence constraints and 18,368,590 have cheap covers. The remaining 796 include 720 with F and 76 with explicit support failures. The separate proof and lists of old-label choices are in audit/eight/advanced/THREE.md. This removes 75 entire proposed matrices, including those responsible for 221,122 of the historical terminal occurrences, without their descendant calculations. Overlap with other native tests is counted only once in the H8 coverage ledger.

There is a shorter alternative in audit/lead/Common-pair.md. If no center pairs z with w, paying z and w forces the three remaining block links to be a perfect matching between the same two blocks, or an eight-cover exists. Compare their endpoints with the other neighbors of z and w. An outside neighbor then forces a cheap cover or a Q. With all endpoints in the two blocks the gap fails immediately. If one center pairs z with w, name it first. Three first-row shapes and the explicit block payments leave only 11,158 unordered pairs to check. This test needs no general price solver. A separate hand analysis in audit/eight/Paired.md also disposes of the three shapes using the same elementary block payments. Together with Part I of audit/lead/Common-pair.md it gives a paper proof of the local obstruction. These approaches have the same scope.

## 9. Logical conclusion and its limits

If the imported theorem, degree argument and finite exclusions described here hold, an admissible 32-set lacking a distinct-distance 19-subset is impossible. Section 1 attains 19. These two directions would give f(32)=19. The most important review question is whether the implemented searches preserve a representative at each earlier decision, especially where a discarded child never produces any later certificate. See Audit.md for the scope tested to date. The candidate lower bound remains provisional. We invite specific challenges to the reduction or to any branch exclusion.
