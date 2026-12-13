# The subcubic input through the required edge count

Pan Arabica Systems · Order 67 · Technical notes

This is the order-specific proof used by High.md. It uses the five-mark case of Local.md and treats the 29-point case via contacts at 10 and 22. All marked estimates and their induction margins refer to Local.md. In this file a **cubic point** has degree three, a **cubic system** has every point cubic.

## 1. Induction and targets

Prove F ≥ 0 for connected cut-free linear F7-free subcubic noncubic systems through 68 edges. This supplies the input on ≤ 65 edges, with room to use the low table. We retain the notation of Local.md, in particular

    Z = 18n + 15m + 10 − 73t,    F = 9Z − 2J,
    S = 9Z − 6r = F − 2η,       η = 3r − J ≥ 0.

Fix an edge count M ≤ 68 and assume the result below M. We have all the local lemmas with this M. For systems G with at most M edges in the class above and

    F(G) ≤ 17,      S(G) < 0,                                           (1)

induct on the edge count of G, keeping M fixed. Write the parameter vector as (n,m,t). The alternatives are

* every low point is exceptional with the structure of §4, including the connected cut-free opposite deletions there,
* (9,8,4),
* for integers a ≥ 2, q ≥ 0,

      P(a,q) = (12a − 7 + 4q, 10a − 7 + 5q, 5a − 3 + 2q).             (2)

We retain three refinements throughout. A negative G must reach the first alternative. No G at (33,28,14) has F ≤ 8. At (29,23,12) every G has J = 0. In the exceptional case J = 3r and n ≥ 15r, so those two specified orders are impossible there. An earlier exceptional system is impossible by F = S < 0.

The principal reduction gives a smaller connected cut-free T in the class with

    (n(T),m(T),t(T)) = (n − 4,m − 5,t − 2),      F(T) ≤ F(G) − 1.      (3)

It has S(T) = S(G) − 15 and is earlier. This excludes negative G. By induction T has (2), since the nine-point option would make G cubic. Thus G has (2) with q increased by one. The coordinates a,q are unique from n,m and the 29-point case has q = 0. The 33-point case at F ≤ 8 would require the 29-point case at F ≤ 7, impossible since J = 0 gives F = 9 there. These observations verify all refinements for every application of (3).

For the remaining reductions write

    L(a,q) = P(a,q) + (5,4,2).

The nonsingleton rows of Local §7, in order of increasing n, have these parameters for (a,q) = (1,0),(2,0),(3,0),(3,1),(4,0),(4,1),(5,0). At F ≤ 33 only the 10-point atom is possible there. Through 37 the only additional row is 22. Local §8 exceptions have parameters L(a,0) − (2,2,1) for a = 1,2,3 and respective minimum costs 86,93,98.

By the primary results G has no leaves and all pairs are compatible. At n ≤ 9 use 2n/3 ≤ m ≤ n − 1, J ≤ floor(n/5) and 11t ≤ 3n + 2m + 1. The latter follows already from the checked cut-free subcubic bound 8n + 7m + 4 − 33t ≥ 0 since r ≥ 1. Substitution leaves only (9,8,4). There are three degree-two points. An eligible one would have a cubic neighbour among its four neighbours. The closed neighbourhood of that neighbour has size seven, and a neighbour on the opposite side has closed neighbourhood of size at least five, with intersection of size one, impossible. Thus J = 0 and F = 0.

Assume n > 9. Some point is cubic. To prove this, if every point has degree two, make a graph on the triples with one graph edge per point joining its two triples. It is simple, connected and cubic, hence of even order m. A minimum cover corresponds to a minimum edge cover of this graph, of size m minus maximum matching size. Indeed a maximum matching extends by one edge per unmatched vertex, and an inclusion-minimal edge cover is a forest of stars, from each of which one can take a matching edge. Each triple deletion drops t, since without a drop the three new marks give E' ≤ 17 − 90 < 0. A minimum after deletion misses the deleted triple entirely. Thus the graph without the corresponding vertex has an edge cover of size t − 1, and a matching of size at least m − t. Every vertex can therefore be missed by some maximum matching.

For completeness this contradicts even order as follows. Say two distinct vertices are related if no maximum matching misses both. Adjacent vertices are related. The relation, extended reflexively, is transitive. Otherwise some maximum matching misses u,w, another misses v, and neither u nor w can be missed with v. In the symmetric difference follow the path starting at v with the first matching's edge. Equal maximal sizes force the path to end with a second-matching edge at a vertex missed by the first matching (an odd path would augment one). Exchanging along it leaves v and at least one of u,w unmatched, impossible. Connectivity now gives at most one missed vertex, and parity gives none. This proves the assertion.

## 2. Boundary of an edge subfamily

Partition G into nonempty X,Y sharing b points. Each list of contacts is sufficient, its positions are low on that side, and b ≥ 2. A packing restricts to the two sides counting every selection at least once. Hence

    E(X) + E(Y) ≤ F(G) + 252b − 90 − 657δ,   δ = t(X) + t(Y) − t(G) ≥ 0.

At δ = 0 a contact set simultaneously prescribable on one side can be deleted on the other without lowering its t, by combining covers. We either finish the auxiliary induction for G or obtain all the restrictions below.

### Two contacts

The total is at most 431, so δ = 0. Two marks force each side connected. Each side has at least three edges, since one or two intersecting triples with only two contacts would leave a leaf of G. Some side X has both contacts individually available by the 250 cost of an unavailable mark. Both are unavailable on Y and they must be incompatible on X, since deleting both on Y at unchanged t would cost at least 500. Splitting therefore gives E(X) ≥ 25, and Local §4 gives E(Y) ≥ 379. Hence E(X) ≤ 52 and E(Y) ≤ 406. Inheritance gives no cut on X, so X has nonsingleton low parameters L(a,q).

The contacts u,v on Y must be nonadjacent. If adjacent, each must have degree two. Deleting the other unavailable mark would already cost 250 and isolating a leaf another 205. Delete u, leaving ≤ 406 − 295 = 111 with no further isolate. A minimum meeting its two links and containing v would contradict unavailability in Y. The five-mark result of Local §7 applies, counting the old occurrence of v and its link occurrence separately. Both pairs must cross. In particular the occurrence of v on the link must be incompatible with v itself, contrary to availability. Adjoin a fresh leaf f on fuv to Y. Sufficiency gives connected cut-free Y⁺, still linear and F7-free. Its t increases by one and its J decreases by at most one by selecting f after losing at most two selections. Thus

    F(Y⁺) ≤ E(Y) − 358 ≤ 48,       F(X) + F(Y⁺) ≤ F(G) + 56.

Since X has at least seven edges, the low table applies to Y⁺ too. Add the parameters of X and Y⁺ and subtract (3,1,1). This gives P with both indices summed. The 33-point case (3,1) in the indices cannot arise, since a positive q in a low row requires a ≥ 3. At negative F(G) the sum bound forces two atoms, giving (17,13,7). The next argument gives J = 0 there, so F = 0.

**The 29-point refinement.** At 29 the two rows are 10 and 22. The proof also works for two tens at 17. Their finite lists show that only leaves are eligible and all incompatible low pairs are adjacent. In particular X has a triple uvw. No eligible point of G could be internal to X, since it would then be an eligible nonleaf there. Choose the fresh leaf f to be w whenever the triple exists, since w is internal to X. Thus Y⁺ itself is an edge subfamily of G. Every other eligible point is in Y. Such a point survives as a selection by restriction to Y⁺, different from f. This contradicts the list for Y⁺. See `BorderTwoEnd.lean`.

Henceforth each nonempty proper subfamily of G has at least three distinct contacts with its complement.

### Three contacts

Each side is connected and cut-free. Two components would each require three contacts. Two branches at a cut would each need two old contacts off the cut, again impossible. Thus each E is at least 45, δ = 0 and the total is at most 683. Suppose E(X) ≤ 96. The contacts are available on X and unavailable on Y. Neither side can be a single edge (cost 97 at three marks and all its points available). Two edges would give a cut. Thus the margins of Local §4 hold.

If every contact pair is compatible on X, delete one contact on Y, preferring a leaf among the contacts. The other two survive and are unavailable, by the zero-saving observation at the start of this section applied to each compatible pair. A deleted leaf cannot isolate a nonleaf, two leaves on one triple are impossible, and in the other case each other mark has degree two. Deletion costs at least 250, leaving E ≤ 388. The two unavailable marks therefore belong to a component of weight two by Local §4. This is impossible. All contacts of any component with the rest of G are marked, either by an old occurrence or by the loss of a triple, so every component has at least three marks by the preceding two-contact argument.

X therefore has an incompatible pair, E(X) ≥ 70 and F(X) ≤ 51. There is also a compatible pair among its three contacts by the incompatible triple lemma. Delete that pair on Y without lowering t. The residue has E ≤ 683 − 70 − 500 = 113 with no extra isolate. Serving the lost links and prescribing the remaining contact simultaneously is impossible. Indeed, this would give a minimum on Y containing the remaining unavailable contact. If either deleted point has degree two the bound is ≤ 68. Write d for the sum of their degrees. At least d − 1 edges are lost, giving at least 3 + 3(d − 1) − (2 + d) ≥ 4 marks when d ≥ 3. Every piece after splitting has all external contacts in G marked, so each needs at least three marks. Two pieces with at least three each or one with at least four cost at least 90, impossible.

Thus we deleted two leaves. They have distinct edges since Y is cut-free with more than one edge. The remaining old mark and the two pairs of surviving link terminals give five marks with multiplicity, and the five-mark result at 113 gives two components. These would require at least six marks by the same contact count. This contradiction also removes the need to study the three-atom configuration in this case. See ThreeChoices.lean through BorderThreeEnd.lean.

We may now use this boundary restriction throughout the remaining cases. For **any** nonempty proper subfamily of G, at least three contacts are required. With exactly three contacts the subfamily is connected cut-free with F ≥ 52. In particular a marked piece covering its external contacts costs E ≥ 97 with three marks and ≥ 90 with four or more.

## 3. Deleting a cubic point

At any cubic x the family K = G − x retains the six distinct neighbours of x. Its t drops by one. Every point in K is available by compatibility with x in G. The six neighbour marks suffice, and x cannot have been selected, so

    E(K) ≤ F(G) + 270 ≤ 287.

Split by all-point availability. The three links and all joins cannot be served together. By §2 each piece has at least three marks and costs ≥ 90. Thus at most three pieces occur. With three, each has at most four marks. The total is divisible by three, and nine marks would cost ≥ 291. Hence all have four marks with total F ≤ 17. All capacities are two, and any h demands use at least 2h occurrences. This gives Hall, impossible.

### Two pieces

There are six marks plus three per join. Two pieces and E ≤ 287 allow at most one join, since twelve total marks would cost at least 360.

**Each piece sees at least three distinct demands.** Here a piece sees a demand if it contains some point of it. Enlarge one piece by the triples of G with at least two points in its vertex set, using the original vertex set to make this decision. The enlarged family is still proper because the other piece is vertex-disjoint from the original. Each point on its boundary lies either in the original vertex set and on an unadded outside triple, or outside the original vertex set and on a newly added triple. For each outside triple touching the original piece these alternatives account for at most one boundary point, as the former applies only to triples with one point in the piece and the latter only to triples with at least two. Thus §2 gives at least three outside triples touching the piece. They correspond injectively to demands by removing x if present. See Majority.lean.

### One join

There are four demands, and

    F₁ + F₂ ≤ F(G) + 45 ≤ 62.

If a piece is a single edge its value is 52. The other piece is precisely a reduction (3), since it loses x, the single edge with its points, and the join, and has value ≤ F(G) + 45 − 52. If both pieces have incompatible marked pairs, each has F ≤ 37. Thus both are nonsingleton rows L(a,0), a = 1 or 2. Add (1,4,1) to their sum to obtain P with q = 1. The sum bound excludes negative F(G) or two 22-point rows. At F(G) ≤ 8 only two atoms fit, giving order 21.

Otherwise one piece B admits arbitrary pairs of marks. It misses at most one demand. If B misses one, this is an internal link in A since the join crosses. Assign that link and another demand seen by A to A, using the tool at F ≤ 62, and the other two to B. If B sees everything, select three demands seen by A and one position of A on each. Any compatible pair (including a repeated position) again permits the other two demands to go to B. If all three are incompatible then A is a single edge by the incompatible triple lemma, already handled. Thus there is no join in a remaining failure.

### Two components without a join

Each has exactly three marks, and each link crosses by the same count of distinct demands. On both sides the three marks are pairwise incompatible, since otherwise the remaining link could go to the opposite side. We have

    F₁ + F₂ ≤ F(G) + 180 ≤ 197,     52 ≤ Fᵢ ≤ 145.

One side costs ≤ 98. We first treat a case for either side A.

**Three leaves on a nonsingleton side.** Assume here that A has more than one edge and all three contacts are leaves. A cubic corner shared by two leaf supports would on deletion give E ≤ 145 + 657 − 162 − 225 − 410 = 5. No further isolate is possible, and all marks may be taken, contradicting the drop. For a shared degree-two corner the lost point and two leaves contain at most one selection. Thus the excess is ≤ 145 + 657 − 3·162 + 2 − 6·45 = 48. No further isolate occurs. The two surviving link terminals and third old leaf cover the external contacts in G of the nonempty residue. Marking the third gives at most 93. This is impossible by §2, since a split with two pieces costs ≥ 180 and a single piece with three marks needs ≥ 97.

With disjoint supports identify any two of the leaves. Linearity and cut-freeness persist. After deletion of their merger one is deleting the original two leaves, whose neighbours on each support are adjacent, so this cannot disconnect the rest. Deletion of any other point respects connectivity under identification. A third leaf remains. Cover size cannot decrease since a cheaper cover would lift at cost at most one and force a minimum with both incompatible leaves. By Local §1 the packing drops by at most six, so the value drops by ≥ 162 − 12 = 150. This forces F7 in each identification at the earlier edge count. The merged point has degree two and must occur on one spoke and a side.

For each pair draw an arrow from the leaf on its spoke to the one on its side. There is a directed path u to v to w in this tournament. For the first arrow name the old triples

    uxb, vyz, xys, xzt, bst.

The centre of the second copy can be named y by exchanging y,z and s,t. Its spoke xys then forces a support wsl since x belongs to u's support. The opposite side through x,z must be xzt, forcing ylt. These are seven triples on ten distinct points, by the copies, disjoint supports and l different from t by linearity with bst. Only b,z,l can meet further triples in A. Delete these seven triples, giving R. At least seven points disappear, including all the contacts of A, and restoring x,y,s suffices. Hence

    F(R) ≤ 145 − 7·160 − 7·135 + 3·657 = 51.

The empty system has F = 90. Otherwise the only possible boundary points of R in G are b,z,l, contradicting §2. This excludes three leaves. The supplied ArrowPath and ArrowSeven lemmas verify the incidence argument. IslandIdentify.lean and IslandPath.lean give the identification and the new bound.

**Replacement on either side.** If the contacts are pairwise adjacent but off a common edge, each has degree two. Deleting two isolates the third at E ≤ 145 + 65 − 205 = 5. There can be no further isolate. No deleted triple could have all its points lost, since that would be the common edge. All remaining marks can be taken, contradicting the cover drop.

If the contacts are not on one edge there is therefore a nonadjacent pair u,v opposite a degree-two contact w. To see this, suppose every nonadjacent pair has a leaf opposite. If w is a leaf it cannot be adjacent to both u,v, as then u,v would be on its edge. If adjacent just to u, then u too must be a leaf, impossible. If adjacent to neither, we have the excluded three leaves.

Add yuv,ywf with fresh y,f using failure at w and the pair. The result is cut-free, at most M − 2 edges since A had at most M − 4, and its F drops by ≥ 59. Delete w and f together. Their degrees are three and one. They are adjacent and incompatible, and the larger system has F ≤ 86. The pair deletion calculation in Local §7 gives no further isolate, drop of one in t, and five marks. The singleton y and the two links must fail together. Calling the result T gives

    E(T) ≤ F(A) − 59 + 65 ≤ 151.

T is connected. Otherwise a component not containing y lies entirely in A − w. It avoids u,v,w and thus all external contacts of A. Its only possible exterior triples in G would be the two edges at w in A, contrary to the three-exterior-triple argument of Majority.lean above. By the corrected five-mark lemma no cut is possible through 151. Thus T has the same order and cover size as A, one fewer edge, and F(T) ≤ F(A) − 129. See IslandGrow.lean and IslandMove.lean.

**Combining the sides.** With F(A) ≤ 98, the replacement is impossible by earlier nonnegativity. All three contacts must lie on an edge, so Local §4 at F ≤ 106 implies that this cheaper side is a single edge. The opposite side cannot also have all three contacts on an edge, since this gives F7 together with the three links through x and the cheaper side. Hence that opposite side admits the replacement. Its original F was ≤ F(G) + 180 − 52. After replacement we have precisely (3), including F(T) ≤ F(G) − 1.

We have proved that unless an indicated reduction finishes the induction for G, **every** cubic deletion is connected and cut-free with F(K) ≤ 107, and its distinct leaf supports are disjoint by Local §4.

## 4. Opposite deletions and exceptional points

At a degree-two point v on vab,vcd, an opposite pair consists of one neighbour on each of its edges. Call v exceptional if some opposite pair is nonadjacent and both of its points are cubic. Otherwise call it ordinary.

### Exceptional v

Take such an opposite pair a,c. Delete a first. In the cut-free system G − a of §3 the point c is still cubic and available, and v is now a leaf. Delete c, losing v. Mark the surviving d and the two links of c away from v. This gives sufficient marks for the residue R. Since at most v could have been selected among a,c,v, the count relative to G gives

    E(R) ≤ F(G) + 2·657 − 3·162 − 18·45 + 2 + 3·45
         = F(G) + 155 ≤ 172.                                        (4)

Any further isolate would save ≥ 205 and is impossible. These three demands cannot all be served since the last deletion lowered t. The parameters of R sum to (n − 3,m − 6,t − 2).

**Connected case and correction.** If R has a cut, apply the corrected Local §3. In the only outstanding case it consists of three capacity-one pieces of value ≤ 32 with one join. Their marks are low since they come from deletions and joins, and each piece has at most M − 6 edges. Thus Local §7 forces three atoms. This gives R of parameters (30,22,12), hence G of parameters (33,28,14) = P(3,1), with F(G) ≥ 165 − 155 = 10. This is an allowed termination of the auxiliary induction and respects all refinements. In particular **no unqualified prescription at 172 is needed**.

Otherwise connected R is cut-free with F(R) ≤ 37. A leaf would by the low table give 10 or 22 points. These yield a cubic G or (25,23,11) with S(G) = 6, both impossible. Hence all ten positions consisting of b,d and the eight endpoints of the four remaining links of a,c are distinct, originally cubic. A repeated endpoint or an originally low one could not survive as a nonleaf.

### Disconnected case

There are at most two components since five marks suffice. With two, at least one link crosses since c is not a cut in G − a. At one crossing the singleton d is opposite the internal pair. It must be incompatible with the crossing point there, and on the other side the crossing point must be incompatible with both endpoints of the internal pair. With two crossings d is incompatible with both crossing points on its side and the opposite two points are incompatible. Otherwise allocation and availability would suffice. Each component therefore costs at least 25 by splitting, so each has E ≤ 147 and inheritance makes it cut-free. Their F values satisfy

    F₁ + F₂ ≤ F(G) + 110 ≤ 127,         25 ≤ Fᵢ ≤ 102.               (5)

**Medium exceptions.** This calculation also applies in §5. The two components have at most M − 6 edges and the vector of G is their sum plus (3,6,2). If a component requires an exception of Local §8, its parameters are L(a,0) − (2,2,1) at cost ≥ 86. The other costs ≤ 41 and has an incompatible low pair, giving a nonsingleton low row L(a',q'). This yields P(a + a', q' + 1). The sum is ≥ 111 so G is not negative. At (33,28,14) with F(G) ≤ 8 the 8 and 22 combination costs at least 86 + 34 > 118, leaving orders 20 and 10 at exact equality 93 + 25 = 118. Equality in (4) and (5) forces a maximum packing of G to lose v and survive otherwise as a maximum packing on each component. The atom's sole eligible point is its leaf, which must be marked since an incompatible pair uses it. Yet every mark is within distance two of v. Hence equality is impossible.

In the absence of such exceptions the medium point-and-pair result excludes one crossing. With two crossings the two positions incompatible with d are distinct, so d is a leaf with those positions as corners. Repeat with a and c interchanged, in the same R. The same holds for b. It suffices now to meet all four links of a,c away from v in two component minima, because adjoining v saves one in G. Both components cannot be single edges since n > 9.

* When b,d lie in different components, each side has its two distinguished corners and two other terminals. In a nonsingleton, the corners are of degree two with a further external incidence, so cannot occur in the other list. The distinguished leaf cannot occur there either, since the two terminals in that list are incompatible with each other while the leaf has no incompatible partner off its support. By Local §8 any corner and any terminal of the other list can be taken together. On a single edge the two lists of size two intersect. Make that choice first if necessary, and take the complementary choices opposite.
* If b,d lie together on a nonsingleton their supports are disjoint. Choose compatible representatives of the two lists opposite by Local §8 or take a common representative. The complementary two corners on the first side are compatible.
* If b,d lie on one single edge bds, the links come from cby,cst,adp,asq. On the opposite side y,t are incompatible and so are p,q. Linearity gives t different from q. If y,p are equal or compatible, take s and serve y,p opposite. Otherwise with all four terminals distinct, y and p each have two incompatible partners, forcing adjacent leaves in a nonsingleton cut-free component. If t = p, F7 has centre d with spokes dvc,dbs,dat and sides vab,cst. If y = q, use centre b with spokes bva,bds,bcy and sides vcd,asy.

Thus outside the listed reductions every permitted opposite deletion is connected and cut-free with the ten distinct cubic terminals. It follows first that a,d and b,c are nonadjacent cubic pairs, then by applying the result to these also that b,d are such a pair. For each opposite pair the closed neighbourhoods now meet only at v. In particular v is eligible, all four neighbours are cubic and each neighbour has only cubic neighbours apart from v. Distinct exceptional points therefore have disjoint closed neighbourhoods. This is the exceptional structure asserted in §1, including the statement about opposite deletions.

### Three cubic neighbours at an ordinary point

Suppose v is ordinary with a,b,c cubic. Then c meets a,b on acX,bcY. In K = G − c the leaf v has degree-two corners a,b. Their other edges are aP,bQ. The support calculation of Local §6 gives a connected R with four unavailable low positions P,Q and

    E(R) ≤ F(G) + 90 + 515 = F(G) + 605 ≤ 622.                      (6)

Here F(K) ≤ F(G) + 90 by §3. A cubic d would also meet a,b and be an extra isolate in R. Thus d survives as a leaf on drs. Both r,s were low in K. Indeed d is ordinary since its neighbour v is low and exceptional points have only cubic neighbours. Any cubic r or s in G had therefore to meet c. The point d is unavailable in R, since adding a,b to a minimum through d would save one in G.

At least one of P,Q misses r,s. Otherwise each of r,s would lose one more incidence (neither can lose two and survive), leaving a single edge where d is available. For such a pair P add dP to R. This raises t by one. The marks d and Q suffice. An edge subfamily omitting the new edge retains old marks as marks or contacts. One containing the edge has d, and either a position of Q, both contacts of P if it consists only of the new edge, or a contact between old edges distinct from d by connectivity of R and its old leaf d.

If F7-free, the output T is in the class with

    E(T) ≤ F(G) + 605 + 90 − 657 + 6 = F(G) + 44 ≤ 61.

In both this application and the independent-marks case of §5, a cut-free output gives (3). The four lost points stay lost and one of the six lost edges and one of the three units of cover number have been regained. Before insertion F(R) ≤ F(G) + 605 − 90. Insertion can cost at most three selections for the packing and changes the value by at most 135 − 657 + 6 = −516. Hence F(T) ≤ F(G) − 1.

**Common argument if T has a cut** (Abstain, AvoidCover, CutAdded). In either case the cost is at most 69. At least one old mark z of T lies on the inserted edge and every marked point off that edge is unavailable in R. Split T. The new edge must lie in a piece C, since as a join its removal could not lower t. By separation some original mark x of T lies outside C. Reserve C entirely. From the other pieces request x and a hit on every join.

Apply the capacities of Local §2 to the other pieces. If Hall fails for h requests, then h ≥ 2 since each join has at least one position outside C. Add the singleton z for counting only. The resulting requests use distinct units of the marked multiplicities after splitting. They use at least 3h − 1 positions, since at most one of the initial requests is a singleton. Including C there are k ≤ h touched pieces of total capacity ≤ h + 1. The summed local lower bound on cost is

    45(3h − 1 − 2k) + 25(2k − h − 1) ≥ 70(h − 1),

impossible. Use the resulting minimum on the union of all other pieces. Take any minimum of R and keep just its points in C. Its discarded points numbered at least the sum of the minima of all other pieces, since their vertices are disjoint from C. Substitute the outside minimum just constructed. This still covers R, includes x and has not increased in size, a contradiction.

Every permitted addition must therefore create F7. The copy contains dP and drs since d has degree two and the new edge must occur. Both r,s have degree two in R, hence neither lost an incidence in passing from K to R. Both P,Q now miss r,s. The centre cannot be d,r,s, so the added edge is a spoke and the centre is on its added pair. The two centres are distinct because a common point of P,Q has degree at most one in R. Both would lie on the other triple of r and also the other triple of s, contradicting linearity. This proves that every ordinary point has at most two cubic neighbours.

## 5. A triple of three degree-two points

If such a triple exists choose one uvw with u adjacent to a cubic x, by taking the last all-low edge on a shortest chain to an edge with a cubic point. Write the edges through x as xur,xX,xY. In K = G − x the leaf u has degree-two corners v,w, since two leaves on one edge would contradict cut-freeness and n > 9. Remove this support to get the connected R in (6), with P,Q the pairs formerly at v,w. Their four low marked positions are unavailable and distinct. A common position would have to be cubic in G in order to survive, but deleting it instead would leave two leaves on uvw.

### Independent marks

If pairwise nonadjacent add any three. On the two marks of Local §5 (one on the new edge and the fourth old point) the excess is at most F(G) + 605 + 45 − 657 + 6 = F(G) − 1 ≤ 16. A legal cut-free result gives (3). The common argument in §4 excludes a cut. Thus all four additions create F7, impossible by the eight-triple argument of Local §5 at the bound 622.

### Adjacent marks

Take an edge ijp with P = {i,g}, Q = {j,h}. Replace ijp by ijq with q fresh as in Local §5. The resulting T has t(R) + 1. Mark i,j,g,h,p. They suffice, and

    E(T) ≤ E(R) − 450 ≤ F(G) + 155 ≤ 172.

For connected T apply the extended connected argument of Local §5. Without a cut we have a leaf at F ≤ 37 and the same vector (n − 3,m − 6,t − 2) excluded in §4. With a cut the h = 2 case there gives a piece W of value ≤ 37 with q incompatible with g, which is off the support of q. Both corners are low. They have degree two in W since a second leaf would give a single edge, and such an edge cannot contain g. This contradicts Local §8. At h = 4 there are three capacity-one pieces with individual value ≤ 32 and one join. Their marks are low by construction. Each piece has at most M − 3 edges. Hence by Local §7 they are atoms. The parameters of T are (30,22,12), so G has (33,28,14) and F(G) ≥ 165 − 155 = 10. All refinements hold.

### Two components of T

By Local §5, p is incompatible with all other marks on its side and q with all old marks on its side. Replace mark i by q as there. Each side costs at least 25 by splitting, hence at most 147 individually, so inheritance gives cut-freeness. The two values satisfy (5) and G has their sum of parameters plus (3,6,2).

Apply the medium exception calculation of §4. Again equality at (33,28,14) and F(G) ≤ 8 would force one selection lost on deleting uvw and a maximum packing surviving in each component of T. Only the leaf can be selected in the atom. On the q side this is the fresh point q and cannot be inherited. On the p side the leaf is p or one of g,h by incompatibility. Each of g,h lies within distance two of every point of uvw. If p is that leaf, one of g,h must be its corner. In G, if p is low its two sides are ijp and the leaf's old surviving support. The point v is adjacent to both i,g, or w to both j,h. Thus p is ineligible. Equality is impossible.

Otherwise both sides have the medium properties. The points g,h must lie opposite q, since q on a nonsingleton has degree-two corners and cannot be incompatible off its support, and a single edge has no such further points. Thus p is a leaf of pgh by Local §8. At least one side is a nonsingleton since n > 9.

It suffices to meet X,Y as well as P,Q together by two side minima, identifying p,q again. Then u covers the remaining triples for a total of at most t(G) − 1. Name the links so Y avoids p and choose a terminal of X different from p. These terminals survive in R since the supports in K have nonleaf corners and x has distinct neighbours. If some endpoint of Y lies opposite this chosen terminal, take one on each side together with complementary distinguished corners for P,Q. In a nonsingleton the corners already have two internal incidences and one external one, so cannot occur in X,Y. The chosen terminals are low and compatible with either corner by Local §8. On a single edge the chosen terminal determines which corner to take. If both endpoints of Y lie on the same side as the chosen terminal, that side is a nonsingleton since three distinct terminals avoid the distinguished leaf. Prescribe the terminal and meet Y by Local §8. If neither corner is present replace the distinguished leaf by a corner, preserving both terminal choices. Take the complementary corner opposite. This excludes the all-low triple outside the reductions already recorded.

## 6. Ordinary cycles

An ordinary point now lies on two edges each with exactly one cubic label, by §§4–5. The other two points in each such edge are ordinary, since a neighbour of an exceptional point would be cubic. Joining these ordinary points gives simple cycles. Their cubic labels cannot be neighbours of exceptional points by §4. Consecutive labels are distinct by linearity and adjacent by ordinariness. Their common triple is a **core edge**, meaning that all its points are cubic. An ordinary third point is precluded by the one-label property, and an exceptional one by §4.

No label repeats, even on different cycles. It would need two cycle edges and a core edge, and its deletion would leave four leaves on disjoint supports. The labels on these four distinct supports would all have to be neighbours on the same one core edge, impossible. Thus each label has one cycle edge and two core edges. A triangle of cycle edges is impossible since deleting one label would leave two leaf supports meeting each other.

### Three consecutive labels

Suppose consecutive labels x,y,z have x,z nonadjacent. Write the triples at those labels as

    xah, yab, zbk, xyp, yzq, xP, zQ,

with P,Q pairs of cubic points. Here a,b,h,k are distinct ordinary points (no triangles), and p,q are distinct by linearity. In K = G − z delete x,y, obtaining R. The only extra isolates are a,b. Each other cubic point loses at most one triple at each of x,z, and the only further edge removed at y is yab. The point h loses just xah and k loses just zbk. The four distinct surviving low positions p,h and P suffice as marks by cut-freeness of K. The point h is a leaf. Neither a nor b could have been selected in G since each has adjacent labels on opposite sides, and x,y,z were cubic. Taking x,y suffices on restoration to K, so relative to G

    E(R) ≤ F(G) − 5·162 − 7·135 + 3·657 + 2·45
         = F(G) + 306 ≤ 323.

Thus the second drop was two. No minimum of R meets both P and {p,h}, since then restoring just a (if p chosen) or y (if h chosen) would suffice in K. At most one mark is unavailable by the 379 bound. If disconnected, each of two components needs two marks, so we could choose available representatives of the two demands in different components. Thus R is connected and F(R) ≤ F(G) + 216.

If p,h are nonadjacent add wP,wph on fresh w. Sufficiency gives no cut. The cover size rises by one and at most four selections are lost. Thus

    F(T) ≤ F(G) + 216 + 162 + 270 − 657 + 8 = F(G) − 1.

There is no F7. Colour just the ordinary points of G that survived. Every edge except wph has even colour count. Any new F7 must use both new triples since w cannot have degree one in a copy. Its total number of coloured incidences is odd. Only its centre has odd degree, forcing a coloured centre, impossible since all coloured points still have degree at most two including h. This is exactly (3). Thus p,h are adjacent, and likewise q,k by symmetry.

Write phs for the surviving support of h. Then s is ordinary by parity, and p is the preceding cycle label. Write qkt similarly on the other side. The point p is available since deleting an unavailable p would cost ≥ 250 + 205 with h lost too. Delete p from R. Let d = 1 or 2 be its degree in R and i ≥ 1 the number of extra isolates. In the result T each survivor of P is unavailable since a minimum lifts with p. The support phs avoids P and the possible other edge of p cannot contain both members of P by linearity. At least one survives, both if d = 1.

No selection inherited directly from G used p or any neighbour of p. Indeed p is cubic and is a label on an ordinary edge. It has no exceptional neighbour, and no ordinary point is eligible. All possible extra isolates are neighbours of p. Thus the original packing survives intact. Counting the marks lost at p,h and all the lost incidences in (1) of Local.md gives

    E(T) + 207i + 45d ≤ F(G) + 711.

At d = 2 two or more isolates give at most 224, impossible for an unavailable mark. At d = 1 both members of P survive so E(T) ≥ 379, again excluding two isolates. Thus only h disappears in addition to p. In particular s survives as a marked leaf since its original degree is two.

### Degree two at p

Now E(T) ≤ 431. The two unavailable members of P lie together in a component T₀ costing ≥ 424. Indeed separate components would cost 500, and T₀ meets a lost edge through p by connectivity of R, so has at least one occurrence besides the two old marks. The leaf s also lies in T₀ since elsewhere it would cost at least 25.

Write b for the marks of T₀. For u in P write v for its other member. We prove

    deg_T(u) + b(v) ≤ 2.

Suppose the sum is ≥ 3. Delete u from T₀. Cover size is unchanged. With D = deg_T(u) the cost left is at most 431 − 160 − 45(1+D), giving 136 if D = 2 or 181 if D = 1. There is no extra isolate. The leaf s survives. The D links and singleton v cannot all be met, since then v would be available in T₀. In the D = 2 case b(u) = 1 by counting lost incidences, so the new weight is at least 3 − 1 + 4 = 6. In the D = 1 case b(v) ≥ 2.

Split and localize an unservable deficient list W of h demands including possible joins. The old mark of s remains a spare even after splitting. Indeed all links, singleton v and all joins are accounted for by just one old occurrence at v and the incidences of the deleted edges and joins. Similarly in the D = 1 case an extra copy at v remains spare.

For h = 2 both demands are confined to one piece. The tool forces F ≥ 84 there. Counting occurrences apart from the spare at s we need at least three marks, or at least four when D = 1 (two pairs, or the singleton with its extra occurrence and a pair). The leaf s adds 45 if inside, or costs a further 25 if outside. Thus the cost is at least 154 or 199, respectively, too much.

For h ≥ 3 let U be the total marks on touched pieces. Then U ≥ 3h − 1 − (D + 1) by counting joins. At D = 2, (2) of Local.md requires h = 3 and U = 5, using up all marks on the touched pieces with the three original requests. No joining incidence can touch them, and every component meets a link of u. This contradicts weight at least six. At D = 1 the lower bound improves to 3h − 2 whether the singleton occurs (extra copy) or is absent (at most one pair). Even h = 3 now costs at least 185. This proves the inequality. See ExtraMarks.lean through WingBound.lean.

Apply it in both directions. Both P positions are singly marked leaves of T and hence already leaves of R. Each has therefore lost a triple through z as well as xP. Its only possible positions there are q and the two members of Q. Both P positions cannot lie in Q by linearity. Thus q belongs to P. But k is a leaf of T on qkt since p is a different cubic label. Deleting the unavailable q would cost at least 250 + 205 = 455, a contradiction.

### Degree one at p

By symmetry q also has degree one in R. The second losses at p and q require p in Q and q in P. Write P = {q,i}, Q = {p,j}. The system T after deleting p has excess ≤ 476. Deleting the unavailable q with extra isolate k costs ≥ 455, leaving no room for another isolate. Thus the final excess is ≤ 21 and the residue is nonempty as only nine points have been lost. Only j can be an unmarked external contact, since all contacts in G − z are marked. Split. Each piece costs ≤ 21, so has exactly two marks and at most three external contacts. This contradicts F ≥ 52 in §2. See WingForce.lean through FinishOuter.lean.

### Closing the cycle

Consequently labels two steps apart are adjacent as well, again on core edges. At length four, to meet three other labels with two core triples each label must occur in an internal triple of labels. Two such internal triples cannot both contain it by linearity. This would partition four incidences into triples. At length at least five the four required neighbours of each label exhaust its two core triples. By connectivity the whole system is the cycle with a triangle decomposition of its square on the labels. Length five fails divisibility by three. For length at least seven each distance-two pair has only the intervening label as a common neighbour in the square, forcing triangles overlapping in edges. At length six two opposite labels meet all four core triples (their two pairs of triples are disjoint). Two ordinary points meet the remaining cycle edges in consecutive pairs. Thus n = 12, m = 10, t ≤ 4, impossible in (1).

This exhausts the ordinary points. The auxiliary induction of §1, including the three refinements, is now complete.

## 7. Closing the edge induction

Suppose a negative H occurs at M. Since η ≥ 0 it satisfies (1). By the refinements all of its 3r degree-two points have the exceptional structure and there are no leaves. Thus

    n ≥ 15r,      J = 3r,      F = S ≤ −3,

using divisibility of S by three. Take any degree-two point, which exists by noncubicity, and apply the opposite deletion of §4. This yields connected cut-free R with parameters (n − 3,m − 6,t − 2). Its Z increases by two and its r by three. All selections apart from the chosen point survive. Therefore

    S(R) = S(H) < 0,       0 ≤ F(R) ≤ F(H) + 20 ≤ 17.

It is earlier, has order at least 12, and the all-exceptional option would give F(R) = S(R) < 0. Hence it has parameters P(a,q). Substitution gives

    n(H) = 12a − 4 + 4q,   r(H) = 2a − q − 3,   S(H) = −3a − 18 + 15q,
    18a ≤ 19q + 41,        5q ≤ a + 5,           2a − q − 3 ≥ 1.

The first two inequalities imply 71a ≤ 300. Checking a = 2,3,4 leaves only (a,q) = (2,0),(3,1). The former has S(H) = −24 and would force F(R) ≤ −4. The latter has S(H) = −12 and R at (33,28,14) with F(R) ≤ 8, excluded by the second refinement. This completes the induction through 68 edges.

Consequently at ≤ 65 edges the low table applies, using threshold M = 68, as do Z ≥ 0 and the auxiliary alternatives. When Z ≤ 1 and 9Z < 6r we have F ≤ 9 and S < 0. The exceptional case is impossible by F ≥ 0. Hence n = 9 or n ≡ 1 modulo four. When there is a leaf and 9Z ≤ 54 we have F ≤ 52, giving the required leaf bounds of High.md §3.
