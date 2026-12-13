# The 67-point exclusion by simultaneous restoration

Pan Arabica Systems · Order 67 · Technical notes

The argument below uses only the following inputs besides elementary facts and the reduction to a critical system. The subcubic input is the main paper dependency. The small requests require a finite check. Their separate verification is essential.

* In the class of linear triple systems without F7 and with at least two more points than edges in every nonempty subfamily, the slack B below is nonnegative. This is the supplied Lean theorem PA757.sparse_inequality. We further exclude Q8 and call this smaller class C⁺. The two forbidden patterns have minimum degree at least two. All four properties pass to subfamilies. A subfamily counts only the union of its triples unless isolates are specified.
* **Subcubic input.** For a connected, cut-free, noncubic, subcubic linear F7-free family with at most 65 edges, put Z = 18n + 15m + 10 − 73t. We use Z ≥ 0. If Z ≤ 1 and 9Z < 6r then n = 9 or n ≡ 1 (mod 4). If 9Z ≤ 54 and there is a leaf, then n belongs to {3,10,22,34,38,46,50,58}, with at most one leaf at 22 for the parameter row used below. At 10 we use the finite list. The leaf statement uses J ≥ 1 when there is a leaf. The congruence uses the auxiliary alternatives with an edge threshold strictly above the input, and F = S in the all-exceptional alternative. See the subcubic proof for definitions.
* **Finite input.** Subcubic tight systems on 10 and 17 points, and their specified expansions (defined in §4), have the properties and request tests in §4. There is no subcubic tight system in C⁺ at (21,18,9). The proof allows a hypothetical leafless tight system at (25,23,11).

## 1. Conventions and elementary inequalities

Write n, m, t for the numbers of points, triples and minimum cover size. Put

    r = n − m,      B = 3n + 2m − 11t,      W = n + 4(r − 2).

The first two quantities add over components. In a connected system call B = 0 tight and B = 1 positive for this proof. A minimum means a minimum cover. A point that occurs in some minimum is available. Compatible points occur together in some minimum. A leaf has degree one. Its other two points on the same triple are its corners. Call a leaf clean when both corners have degree two, and write L for the number of clean leaves. High means degree four. The shadow graph joins points whose pair lies in a triple. A cut means a cut vertex in this graph.

Deleting a point means dropping all its incident triples, then discarding isolates. The cover size drops by at most one, with equality exactly for an available point. If B ≤ 4 all points are available, since an unavailable point would cost at least 3 + 2 = 5 units. At B ≤ 1 deleting a point of degree d with s other points lost gives B' ≤ B + 8 − 2d − 3s, so d ≤ 4. Also there is no cut. A split into nonempty parts sharing just one point has sum of slacks at most B + 3 ≤ 4, by subadditivity of t. Both minima can therefore use the common point, saving one and reducing that upper bound by 11, an impossibility. In particular a component left after deleting points must have at least two distinct contacts with the lost triples if it has any, since a lone contact would be a cut.

In a connected nonsingleton (more than one triple) at B ≤ 1 no triple has two leaves, by absence of a cut. Leaf supports are disjoint, as a shared corner would have d ≥ 2 and s ≥ 2, giving negative B'. Leaves and their corners are incompatible, since the leaf can be dropped from any cover taking both. A tight nonsingleton has only clean leaves, by the same deletion bound with s ≥ 1. In tight systems two nonleaves are compatible, as are a leaf and any nonleaf off its support. Otherwise deleting the pair drops t by exactly one (availability and incompatibility) and loses at least three triples, giving B' ≤ 5 − 6 < 0.

**Point and pair tool.** In a tight system one may prescribe z and meet a pair p,q not adjacent in the shadow, in a single minimum. Coincidence reduces to availability. Otherwise on failure add ypq, yzf on fresh y,f. The cover size rises by one, since an old-size cover has to be an old minimum, and taking y always suffices with one. Sparsity holds by adding the triples in this order, each with a fresh point. Peeling f and then y excludes new forbidden patterns. Linearity is immediate. This lowers B by one, impossible. Consequently two leaves on disjoint supports are compatible, by prescribing one and asking for its corner or the other leaf. These facts prove the complete tight incompatibility description, including the single edge.

Two unavailable incident points (points of positive degree) in any C⁺ system force B ≥ 6. If nonadjacent, add their triple with a fresh leaf. This raises t by one at a cost of five in 3n + 2m. If adjacent, remove their triple. This preserves t since even removing all triples of one unavailable point does so. No minimum after removal can use either unavailable point, as it would cover the old system. The third point survives, since otherwise it could be exchanged for either unavailable point in an old minimum. Replace that third point on the removed triple by a fresh leaf. This raises t by one, costing three in 3n + 2m, even allowing formerly isolated positions to be restored. Both operations preserve C⁺ by stripping the leaf.

## 2. Four simultaneous demands

Consider one high point x whose deletion from a connected B ≤ 1 system leaves components. There are no extra isolates and B is unchanged. Its four triples leave four disjoint pairs or links. An internal link is a nonadjacent pair in its component by linearity. No selection of minima in the components meets all four links, since t has dropped. Every three can be met. Otherwise restoring just those triples costs one in t with only 3 + 6 in 3n + 2m, impossible. This reasoning also works for just the components touched by a centre in a simultaneous deletion, on restoring that centre by itself.

The link multigraph has the components as vertices and allows loops. It is connected (otherwise proper groups could be met separately). Each vertex sees at least two distinct links, since one could meet the other three and adjust a lone component by availability. Four vertices would force a cycle, allowing each component to meet one demand. Thus there are at most three.

With three vertices each must have incompatible contacts. Otherwise give one with fully compatible contacts capacity two and the others one each. Hall's conditions hold. No vertex supports two loops since the contact counts are 4,2,2 or 3,3,2 and the multigraph is connected. At most two links avoid a given vertex. These bounds on links contained in subsets give the required assignment. Each assigned demand uses an arbitrarily chosen endpoint in that component.

For the following finer conclusions suppose each component has the point and pair tool, each tight component has only the incompatibilities of §1, and any positive component has no triangle and no four-cycle of incompatibilities. In a tight system a triangle of incompatibilities occurs only on a single edge and there is no such four-cycle. On four distinct contacts there are at most two incompatible pairs in a tight component (disjoint supports), and at most three in a positive one (a forest).

* With three vertices and a loop, assign the loop and an incident crossing together by the tool. In the 4,2,2 case deleting the loop leaves a triangle. In the 3,3,2 case the loop is at a 3, and the other two vertices still each see a link among the remaining two. Those two links are between or within those other vertices, hence assignable one each. With no loops the 4,2,2 case would force all four incompatibilities between the two groups of two contacts at the central vertex. Indeed a compatible choice across the groups leaves one demand to each external vertex. This is impossible. In the 3,3,2 case the two 3's are joined twice and each is joined once to the 2. At either 3, any compatible two would leave one assignable link for each other vertex. Both 3's are therefore single edges. The two contacts at the 2 must be incompatible, since otherwise the two parallel links could be served separately by the singles. Call this arrangement **E**.
* With two vertices having loops on both sides, divide the demands two each, giving each its internal links (at most two) and applying the tool. Two internal links can be served by prescribing one endpoint of one of them. If all four cross, among the six complementary two-two assignments at most 2 + 3 are obstructed, as at least one component is tight.
* With three crossings and a loop at A the opposite three contacts are pairwise incompatible. Otherwise A could serve its loop with the remaining crossing. The opposite component is a single edge. Moreover A cannot meet its internal pair and two of its three crossing contacts together.
* With two crossings and both loops at A, A can meet both internal pairs P,Q. The two opposite crossing contacts must be incompatible. Writing R for the pair of crossing contacts at A, no minimum there meets all of P,Q,R. Adjoining xP and xQ to A is legal, so r(A) ≥ 3 by sparsity. One crossing with three loops on one side would leave the other with only one incident link and is impossible.

## 3. Scalar consequences of the subcubic input

At B = 0 or 1 an incident connected subcubic system in C⁺ meets all the stated hypotheses. In particular r ≥ 2 prevents cubicity. We have

    11Z = 110 + 73B − 2n − 19r,     5n ≡ 2r + B (mod 11),    n ≥ 2r − 1.

The size bound follows by adding intersecting triples. For tight systems r ≤ 4 (also by the Lean subcubic bound 3B + 4 − r ≥ 0). The possibilities before the auxiliary alternatives and the finite input are

    r = 2       3,14,25,36
    r = 3       10,21
    r = 4       17.

At 36, Z = 0 violates the congruence alternative. At 21 use the finite input. At 14,25,17 the leaf bound rules out leaves. Thus tight nonsingletons have at most one leaf, only possible at 10.

For positive systems r ≤ 7 by the Lean bound. Every leaf uses three points in a disjoint support, so 3m ≥ 2n − n/3, or 9r ≤ 4n. Now W ≡ 1 (mod 11) and 2W + 11r ≤ 167. At W ≥ 67 only (n,r,Z) = (67,2,1) and (63,3,0) survive these tests. Both violate the congruence alternative. The other possibilities are displayed below. Entries along each row start at r = 2 and increase r by one.

| W | n | sufficient bound on L |
|---:|:---|---:|
|56|56,52,48,44|0|
|45|45,41,37,33,29,25|1|
|34|34,30,26,22,18|2|
|23|23,19,15|3|
|12|12,8|4|

For W = 56,45 every entry has 9Z ≤ 54 and is leafless by the input. For W = 34 all except n = 34 also have 9Z ≤ 54, so the only possibility of a leaf there is at 22 with at most one. The remaining entries use 4L ≤ 3r, since each disjoint clean support uses four units of the total degree deficit from three. This proves

    W + 11L ≤ 56.                                                   (A)

## 4. Tight systems, allowing high points

Here are the precise extra tests used in the induction.

1. On each tight subcubic 10 or 17 and each indicated E expansion of these orders, test disjoint pairs P,Q,R with P,Q internally nonadjacent. Whenever adding xP,xQ on a fresh point introduces neither forbidden pattern, a minimum meets all three pairs.
2. On the 17's, for a nonadjacent pair and three other specified points a minimum meets the pair and contains at least two of the three. On the 10's with a leaf this is needed only if all five avoid the leaf.
3. The subcubic 10's have at most one leaf. The expansions to test attach the six triples

       abc, def, xad, xbe, xcp, xfq

   on seven fresh points to p,q a leaf and corner of a single edge (to get 10), then of any tight 10 with a leaf (to get 17). Both choices of corner are allowed. The two triples abc and def can be interchanged, covering both orders of p,q.

By strong induction up to 67, the only tight orders needed are 3,10,14,17,25 with r respectively 2,3,2,4,2. Only the first two can have leaves, with at most one at 10. At 10 and 17 the checked lists suffice. The subcubic case is §3. Otherwise delete a high point. The tight components left have deficits summing to r + 3 ≥ 5, ruling out a lone component by induction. Apply §2 using only tight components.

With three components E has opposite incompatible contacts on a single edge or a ten with a leaf by induction and §1. The two singles each use all three contacts, so there is exactly the displayed expansion. Any leaf in the ten is consumed. In expanding a single edge the third point remains the only leaf. With two components and two crossings, r(A) ≥ 3 gives A of order 10 or 17, contrary to test 1. With three crossings, sparsity of the whole gives r(A) ≥ 3, since the other component is a single edge. Test 2 excludes order 17 and requires that any leaf in a ten be consumed. Thus this case gives only a leafless 14. This proves the induction.

## 5. Positive contacts at small and large orders

The point and pair tool of §1 also holds in every positive system except possibly order eight. Indeed the enlarged system on failure is tight with a leaf, forcing its order to be ten. Here and below it suffices to apply this argument to systems of order at most 65. Throughout this section restrict positive systems to at most 65 points. The added pair of triples then stays within the order limit of the tight induction.

**A stronger restriction on incompatibility.** At B ≤ 1 a nonleaf x has at most one incompatible partner. If there were two distinct partners, delete x. The resulting slack is at most 5 − 3s with s extra isolates. Every partner still incident is unavailable there, since one could adjoin x to a minimum. At s = 0 the two-unavailable bound of §1 gives a contradiction. At s = 1 at least one partner survives and the slack is at most two, again impossible. Larger s gives negative slack.

In a nonsingleton with the tool, two leaves cannot be incompatible. They are on disjoint supports, so prescribing one while meeting the pair consisting of its corner and the other leaf proves compatibility. Hence every edge of the incompatibility graph has an end of graph degree one. In particular that graph has neither a triangle nor a four-cycle. Even at positive order eight, a triangle or four-cycle would require at least three leaves and hence nine points. The stronger restriction, the star forest argument with the tool, and the order-eight triangle exclusion are checked in lean/Incidence.lean. The four-cycle exclusion at eight follows by the same count and is unnecessary for the proof.

**Large positive systems.** At order at least 28, every leaf is clean and the only incompatibilities are between leaves and corners. Here is a short Hall argument. The core statement about clean contacts is formalized in lean/Large.lean using just the size and leaf conclusions of §4 as hypotheses.

Delete any two incompatible points. The drop in t is exactly one by availability and incompatibility. If d triples are lost and s extra points isolated, then B′ = 6 − 2d − 3s. We claim d ≤ 2. Otherwise d = 3, s = 0 and the remaining system has only tight components, on at least 26 points in total.

The three lost edges give at most three demands, each a singleton or pair of surviving points. A singleton comes from an edge containing both deleted points, so at most one demand is a singleton. A pair is internally nonadjacent by linearity. Every component is touched by a demand by connectivity. Giving each component a minimum meeting its assigned demands cannot serve all demands, because that would undo the drop in t.

Give capacity two to each component of order greater than ten, and one to the others. These are valid capacities by §4 and §1. In the larger components all points are pairwise compatible. An assignment is possible unless some set of demands sees less total capacity than its size. Three deficient demands would comprise all demands and see every component. Total capacity at most two allows just one component of order at most 25, or two of order at most ten each, both impossible. Two deficient demands must be confined to a single component. At least one is a pair, so meet it together with a position of the other demand by the tight tool. Another component exists by the size bound and must see the third demand. Meet it there by availability. One demand cannot be deficient. This proves the claim.

Two incompatible nonleaves would lose at least three triples. A leaf paired with a nonleaf off its support would also lose at least three. Two leaves are compatible by the tool. Finally a leaf is incompatible with either corner, so neither corner can have degree three or more, and both are nonleaves. This proves the assertion.

## 6. Delete and restore simultaneously

Suppose H is the critical system, with n = 67, m = 65, t = 30, B = 1 and r = 2. It is connected, also immediate from r. Choose an inclusion-maximal set I of high points no two lying on a common triple. For any subset of k of them the removed triple sets are disjoint, so 4k ≤ 65. The residue D has a triple and t(D) ≥ 30 − k, by taking all k back. If s extra points disappear,

    0 ≤ B(D) ≤ 3(67 − k − s) + 2(65 − 4k) − 11(30 − k) = 1 − 3s.

Consequently s = 0, t(D) = 30 − k, B(D) = 1, even for the empty deletion. These identities apply in every order of restoration. On deleting all of I each remaining high point has lost a triple by maximality, so D is subcubic. There is exactly one positive component P, all the others tight. If I is empty §3 already contradicts W(H) = 67.

First restore every centre with no contact in P. No restored triple contains another centre. Thus P is unchanged, and all other components are still tight by additivity and nonnegativity, though some may now have high points. Every remaining centre touches P.

**The exceptional eight.** If P has order eight, first restore any one remaining centre, which exists since H is connected and larger. Include the components it touches in the new P. The result is connected positive. There must be at least one tight component touched since the old r = 3 would otherwise fall to zero. With one tight component of order 3,10,14,17,25, the new (n,W) respectively are

    (12,12), (19,23), (23,23), (26,34), (34,34).

At most one clean leaf comes from the old P. Two disjoint clean supports there would use ten of the fifteen incidences, forcing the other two points to use five incidences across three triples, impossible by linearity. A clean leaf after restoration from a nonsingleton piece was already clean, since its old corners were nonleaves. At most one leaf survives from any tight piece (a single edge has at least two contacts). Thus the new L is at most two. With two tight components, both have incompatible contacts by the first part of §2. Each is a single or a ten with its leaf consumed. For two singles, one of each, or two tens, respectively, we obtain

    (n,W,L upper bound) = (15,23,3), (22,34,2), (29,45,1).

In every case (A) persists. In particular this step needs no point and pair tool on eight points.

All remaining centres touch the current P, now of order different from eight. Regard each centre first as restored by itself and apply §2 to the touched components. The new positive component has gained exactly one unit of cover size over the sum for the pieces involved. If there are two components with two crossings, A cannot be tight by test 1. Thus the satellite opposite P is a single or a ten with a leaf, and in the latter case it is incident with only two of the four restored triples. Three crossings force a single opposite P. Three components give E with two singles and an incompatible pair in P. The only remaining case is a centre in P alone. The argument for a single restoration uses the tool only if satellites are present, so P then has at most 63 points.

Write j for the number of remaining centres, s for the number of remaining single edges and u for the number of remaining tens. There are no other components by connectivity of H. A ten must be touched by at least two centres. If just one touched it, exactly nine triples of H would meet those ten points, seven internal and two crossing. The remaining 56 triples on at most 57 points contradict sparsity. A centre touching a ten touches no single.

Direct addition, using the values of r and the loss of three in r per restored centre, gives

    67 = W(H) = W(P) + 11q,          q = s + 2u − j.

Here q ≥ 1 by (A). Assign each single arbitrarily to one incident centre. At most j − 2u centres receive singles. Each receives at most two, so at least q receive two. Choose exactly q of these E centres. Their single edges are disjoint components by assignment. In particular we may add any subset of these extensions to P and get a connected positive system whose t rises by exactly three per extension (two singles and a centre). The other pieces can be left aside, since they are disjoint and the equalities from simultaneous deletion hold.

**Charging the extensions.** Fix any one of the q and put back the other q − 1 first. The resulting connected positive system has order n(P) + 7(q − 1) ≥ 28. Indeed for W = 56,45,34,23,12 the required q is 1,2,3,4,5 respectively and the least possible current orders from §3 and the eight-point step are 44,25,18,15,12 respectively. This system has at most 60 points since one E is still absent.

The last terminal pair must still be incompatible there. If a minimum contained both positions then adding a and e in the notation of §4 would hit both singles, the two bridges xad,xbe and both terminal triples, costing only two extra. But three are required. By §5 one terminal is a clean leaf there. It belonged to P, and was already a clean leaf there since no degrees decreased and P was a nonsingleton with nonleaf corners.

This chosen leaf **cannot occur in any of the other q − 1 extensions**. It is already incident to an edge of P, and the extension would give it a second incidence. Repeating the last-extension argument for every choice therefore gives q distinct clean leaves of P, even allowing arbitrary coincidences of other terminals.

We conclude 67 = W(P) + 11q ≤ W(P) + 11L(P) ≤ 56, a contradiction. This argument charges only disjointly assigned satellites. Other centres may share terminals or satellites arbitrarily. In particular there is no inference from a list of scalar profiles to a classification of systems.
