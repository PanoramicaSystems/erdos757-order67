# Local estimates for the subcubic proof

Pan Arabica Systems · Order 67 · Technical notes

The five-mark case requires an exception. Section 3 gives a counterexample to the unrestricted assertion and proves the form used here. The argument only needs the induction through the edge counts indicated in Subcubic.md. This file and Subcubic.md use F for a numerical value, independently of the real set in Setup.md.

## 1. Accounting with marks

All families here are linear, F7-free, subcubic and have no cubic component. This class is hereditary under deletion of triples, since a cubic component would use every incidence at its points already. We do not require sparsity or absence of Q8 here. Ignore isolated points unless explicitly counted during deletion. Terms such as cut, available, compatible, support and minimum have the meanings of High.md. A low point has degree one or two. N[x] denotes its closed shadow neighbourhood, including x itself.

An eligible point is a leaf, or a degree-two point v on vab,vcd with

    (N[a] ∪ N[b]) ∩ (N[c] ∪ N[d]) = {v}.

Pack eligible points with pairwise disjoint closed neighbourhoods. Write J for maximum size. With c connected components put

    Z = 18n + 15m + 10c − 73t,       F = 9Z − 2J,
    r = n − m,     η = 3r − J,       S = 9Z − 6r = F − 2η.

Here t denotes minimum cover size. These quantities add over components. The total degree deficit from three is 3r, hence η ≥ 0. For the rest of the proof fix an edge threshold M and assume F ≥ 0 on every connected cut-free system of the class with fewer than M edges. Call these edge counts earlier. This is an induction assumption, never applied for the first time at M.

Marks are occurrences of points, with repetitions allowed. Require at least two distinct marked points per component, and in the shadow minus any one point each remaining component must contain a surviving mark. Equivalently every nonempty edge subfamily must have at least two distinct points marked or shared with its complement. Indeed, with at most one such point, delete it (or use the unmarked component outright). Conversely an unmarked component after deleting a point yields a subfamily with at most that one boundary point, by taking all edges meeting the component. The same test proves that after deleting edges one may retain surviving marks and mark all surviving endpoints of lost edges once per lost incidence. In a connected cut-free input after a nonempty deletion these new marks alone suffice. Mark sufficiency then holds independently in each component. Write b for mark count and use

    E = F + 45(b − 2c) = 162n + 135m − 657t − 2J + 45b.

A surviving selection stays eligible when edges are dropped, and neighbourhoods shrink. On adding a triple discard selections whose closed neighbourhood touches its old endpoints, at most one per old endpoint. This suffices because only the endpoints themselves or their neighbours can have their eligibility affected. Adding ypq,yzf with y,f fresh costs at most two selections in total since f may be added after discarding those touching p,q,z. Replacing ijp by ijq with q fresh and p surviving preserves a packing on the same selected points. A selected i or j has a private neighbour in place of p, and no new opposite intersection. At a different selected point a new intersection at q would need i,j on opposite sides, which their old adjacency precludes. Neither i nor j can both be selected, and the new q is private to these two. Identifying leaves on disjoint supports costs at most six selections, by discarding all whose closed neighbourhoods meet either support.

If h points of total degree d are deleted with s further points isolated, w old marks lost and a cover drop of a, then

    E' ≤ E − 160h − 205s − 45(d + w) + 657a.                    (1)

For a connected cut-free input with only new marks use F − 90 in place of E and w = 0. Indeed each deleted triple pays for three incidence marks. The deleted points save d marks, each extra isolate saves at least one, and at most h + s selections are lost. Save another 45 for every extra lost incidence and 2 for each unit by which h + s overestimates the selections lost. An unavailable point has cover drop zero. Its deletion thus costs at least 205, at least 250 if marked and 295 if marked of degree two. In a connected cut-free system at F ≤ 107, for example, all points are available as soon as the marked nonnegativity below is proved. Deleting an edge alone without cover drop and keeping all vertices costs nothing or improves E if replacing the edge by three marks. Dropping a duplicate mark saves 45.

### Splitting at cuts

Every earlier sufficiently marked system has E ≥ 0, as does a connected one at M with a cut. Moreover, in any of the ranges

* E ≤ 204,
* E ≤ 249 with a repeated mark,
* E ≤ 404 with all points available,

we may delete joining triples to leave connected cut-free pieces on the same points. Each join meets at least two pieces. Cover sizes add to the original t, and piece excesses with the old and all joining incidences marked sum to at most the original E. Within a connected input the incidence graph of joins and pieces is connected. If it had a cut, at least two pieces have old marks.

Prove this by induction on the edge count. Treat components separately. At a cut x there are l = 2 or 3 branches obtained by restoring x to each component of the shadow minus x, retaining its triples there. Each branch has the old marks off x and one mark x, which suffice by the subfamily criterion. At least one old mark occurs off x per branch. Call a branch active if a minimum there can contain x. An inactive branch costs at least 250 by (1) and induction. For g ≥ 2 active branches, combining their minima saves g − 1 copies. Restricting a packing to the branches counts every selection at least once. Hence

    E ≥ −162(l − 1) − 45l + 657(g − 1) + 250(l − g) ≥ 405.

At g = 0, x is unavailable since a cover containing it exceeds the sum of the branch minima. Deleting it costs at least 250 by degree alone. For g = 1 delete all triples through x in inactive branches. Removing them there preserves those branches' cover sizes by unavailability. The surviving active branch can take x and meet all deleted triples, proving equality of total cover sizes before and after. Marking every joining incidence cancels the cost of the deleted triples. Any additional isolate costs at least 205 and cannot have been available. If all points were available they remain so, since each old minimum restricts to minima. Thus the split continues with no loss of vertices in the stated ranges. For a duplicate, drop one occurrence first and restore it afterwards. This proves the assertions including nonnegativity, using the earlier cut-free assumption at terminal pieces.

## 2. Prescriptions and the primary induction

For connected cut-free inputs at j ≤ M edges and F ≤ 29 we prove simultaneously

1. Nonleaves are pairwise compatible. Both corners of each leaf have degree two.
2. A leaf forces (n,m,t) = (10,7,4) and F = 25. Call such a ten with a leaf an atom.
3. Below 25 there are no leaves and all pairs are compatible.

Until this induction is complete, references to these three statements in arguments at j use only smaller edge counts unless already proved at j. Afterwards put j = M + 1 in auxiliary lemmas, retaining their separate M margins. Input at M is used only as explicitly stated.

**Prescribing a point and meeting a pair.** Take low z and two other low points p,q nonadjacent to each other in a connected input. If no minimum takes z and meets p,q, add ypq,yzf on fresh y,f. The increase in t is exactly one. These triples preserve linearity, subcubicity and F7-freeness by peeling, and the output has a leaf. A cut-free input stays cut-free. In a marked input consuming one occurrence at each of z,p,q and marking y,f suffices. Indeed, after removal of an old vertex any part losing its only mark is attached via one of the consumed positions to y. Removal of y leaves f attached to z and removal of f leaves y attached. The changes are at most

    ΔF ≤ 324 + 270 − 657 + 4 = −59,      ΔE ≤ −104.

Consequently the prescription succeeds for cut-free F ≤ 58 or marked E ≤ 103 if the output is earlier. The bounds increase to F ≤ 83 or E ≤ 128 if the output has fewer than j and at most M edges. In this second range it would have a leaf at value at most 24. For marked outputs with a cut split first, so the leaf survives in a piece with F ≤ 24. This contradicts the earlier primary claims. A coincidence of z with a pair member needs only availability. We call these two ranges of the point and pair argument the tool.

**Capacities.** When trying to meet demands in minimum covers, each demand uses its own marked occurrences and requires one of them. After splitting, include each join as another demand using all three of its marked incidences. At total E ≤ 204 every point of every earlier piece is available by (1). Give capacity two to a piece if all its marked points are pairwise compatible and one otherwise. Coincident positions are served by availability. In earlier pieces with fewer than j edges a capacity-one piece costs at least 25 in F. If Hall's theorem applied to these capacities gives an assignment, choose the specified one or two positions in each piece and combine the minima. Otherwise h demands see k < h pieces whose total capacity is below h. Let u count **all** marks on those pieces including other occurrences. Then

    E ≥ 45(u − 2k) + 25 max(0,2k − h + 1)
      ≥ 45(u − 2h + 2) + 25(h − 1).                           (2)

The first line counts necessary capacity-one pieces. For fixed h,u it decreases as k increases to h − 1. The same count applies inside a selected portion of the pieces if some joins have been shortened to their remaining occurrences.

**Localizing a failure.** If the complete list cannot be met, take a deficient sublist of *largest cardinality*. This sublist itself cannot be met by local minima on its pieces. Indeed, reserve all those pieces. On the remaining demands Hall holds using only unreserved pieces, since otherwise adjoining the new deficient demands to the chosen sublist gives a larger deficient sublist. A solution inside could therefore be completed outside. This also works for labelled requests with repeated positions, with a separate mark used by each occurrence. Conversely if a deficient sublist is unservable inside, enlarging it to include a singleton on a capacity-one piece keeps both properties. This observation replaces several outside assignments. See `Reserve.lean` and `HallCost.lean`.

All pairs used with the tool are internally nonadjacent and all the positions are low. A piece with two marks and capacity two is free. At E ≤ 24 every piece is free, has no leaf, and all marks can be taken simultaneously. We use the following additional consequences on systems whose split pieces are earlier with fewer than j edges.

* **E ≤ 94.** Serve pairs and at most one singleton when each piece has at most M − 3 edges. For h ≥ 3, u ≥ 2h − 1 costs at least 95. For h = 2 only the singleton and a pair in a three-mark piece fit, since a join meets at least two pieces. Its F ≤ 49 permits the first tool bound.
* **E ≤ 139 with pairs only.** Use the same M margin. Now h ≥ 3 costs at least 140. At h = 2 two pairs occupy a four-mark piece with F ≤ 49. Prescribe one endpoint while meeting the other pair.
* **E ≤ 128, two pairs and one singleton.** Suppose there are at least six marks before splitting and the pieces have at most j − 3 and M − 3 edges. Assume either that there are at most two components or that the original demands touch all components. For h ≥ 4 a join is needed, so u ≥ 2h and the cost is at least 165. At h = 3 one piece costs at least 135. On two pieces only the five original demand occurrences fit, with no joins to the rest. These pieces would already be two whole components containing all the original demands. Either hypothesis leaves no room for the sixth mark. At h = 2 the deficient piece has at least three marks so F ≤ 83. Use the second tool bound.

In each h = 2 case the indicated internal solution contradicts localization. The arguments also apply with fewer originals, so long as the hypotheses on marks, components and singleton count still hold.

## 3. The corrected five-mark lemma

Consider a connected marked system **with a cut**, exactly five low marks used by one singleton and two internally nonadjacent pairs, with the preceding j − 3 and M − 3 piece margins. At E ≤ 164 these demands can always be met in a minimum. At E ≤ 172 the only additional possibility on failure is a split with one join and three capacity-one pieces of individual F ≤ 32 and E in total at least 165. Once the low table in §7 is proved, those pieces must be atoms. The proof of that table uses only the lower range here.

Use (2). For h ≥ 4, u ≥ 3h − 4, since the three originals save 2 + 1 + 1 over triples. Thus h ≥ 5 costs at least 235. At h = 4 the only possible deficiency has u = 8, k = 3, each capacity one. The eight occurrences comprise all five originals and exactly one join, with no incidence to anything else. Connectivity gives the asserted split. Its cost is at least 90 + 75 = 165 and each F ≤ 172 − 90 − 50 = 32.

At h = 3 a single piece would need at least the five original marks and a joining incidence, costing ≥ 180. Two pieces can have at most six marks. Three original demands require also at least one joining incidence in each, impossible. A singleton, pair and join on six marks leave no path to the remaining pair. At h = 2 the deficient piece must contain two originals and a joining incidence. Its F ≤ 82 permits the tool, contradicting localization. The precise formal statement is `Light.five` in `Five.lean`.

**Why the exception matters.** In three copies on consecutive ten-point intervals of the triples

    012, 137, 567, 458, 278, 349, 689

(with decimal digits denoting single labels), join points 1,11,21. Prescribe 0 and ask for a hit on each of {2,10} and {12,20}. Every minimum consists of three atom minima. The prescription forces 0,10,20 in succession, ruling out the join. The marks suffice, the pairs are nonadjacent, the order is 30 and E = 165. For an explicit edge-count margin take M = j = 26. The system has 22 edges and each ten-point piece has seven. The earlier nonnegativity premise itself follows from the corrected induction through 68. The script scripts/five.py computes all products of the minimum covers on the three pieces. Independently, scripts/five_check.cpp checks sufficiency on all 4,194,303 nonempty edge subfamilies. Its dynamic program processes vertices in order, retaining for each set of covered constraints the minimum number chosen so far and the number of ways to attain it. The choices to include or exclude the next vertex exhaust the possibilities. Discarding a state only when some missed constraint has no remaining point, and merging states with the same covered constraints at their optimum, preserves the optimum and its multiplicity. For every proper subset of the three demands the optimum is 12. For all three together it is 13. Both methods find 29,078 unconstrained minima. Here the estimate u ≥ 3h − 3 would fail. The numerical exception will instead be charged in the opposite deletion step of Subcubic.md.

## 4. Other local consequences

**Primary claim 1.** In a connected cut-free j-edge input at F ≤ 29 use (1) for availability. Delete two incompatible nonleaves. This drops t exactly one. If adjacent, at most one could be packed. The residual E is at most

    F + 657 − 324 − 270 + 2 = F + 65 ≤ 94.

Here the 270 includes 90 from starting unmarked and 180 for degree sum at least four. If nonadjacent the bound increases to 96 with pairs only. There is no additional isolate, at least three triples were lost and all residual marks are low. The capacity results serve the links and possible singleton, contradicting the cover drop. Deleting a cubic corner with a leaf costs at least that leaf as an extra isolate and the cubic corner is ineligible. Thus E ≤ F + 65 and the two pairs and singleton again can be served. Two leaves on one edge would require the single edge by cut-freeness, where F = 52. This proves claim 1.

**Inheritance.** In a connected sufficiently marked input with low marks, fewer than j and fewer than M edges, incompatible marked points persist in a single piece through E ≤ 153. This extends through E ≤ 183 if there are at least three marks. In particular, a connected graph of incompatibilities spanning the marked positions forces no cut.

Prescribe the two points by singleton demands and include the joins of one fixed splitting. Apply localization to a failure. Without a join the two requests are unservable only if they are incompatible in the same piece. With a join we need h ≥ 3 and u ≥ 3h − 4. For h ≥ 5 the cost is at least 235. At h = 4 the only possibility is u = 8 on three capacity-one pieces. These are the two singletons and two joins, with no unused incident marks. Connectivity forces the whole split, so there were only two old marks, but the cost is at least 165.

At h = 3 we must have two capacity-one pieces and u ≤ 6, so there are the two points and a join. If both points are on one piece and compatible there, serve the join opposite. Otherwise they lie on separate pieces. One piece contains two positions of the join and these are nonadjacent there. At u = 5 the three demands consume all marks on the two pieces. Again there were only two old marks, giving E ≤ 153 and each F ≤ 153 − 45 − 25 = 83. At u = 6 each F ≤ 183 − 90 − 25 = 68. Both pieces spare at least two edges relative to the input (the join and one opposite). Use the second tool bound to take the point together with a joining position in the piece with two positions, and take the other point opposite. This contradicts localization.

For the final assertion, all marked positions thus lie in one piece. The first split at a cut would have put an old mark off the cut on each side by sufficiency. This is impossible. This proof, including the edge margins, is formalized in `HomeCost.lean`, `HomeJoin.lean` and `Persist.lean`.

**Two unavailable marks.** With all marks low, on at most j − 2 and M − 3 edges two distinct unavailable marks cost at least 379. In a common component with at least three marks the cost is at least 424. Separate components already cost 500. Suppose their component costs ≤ 378 or ≤ 423 respectively. Delete one mark as a point. An extra isolate costs at least 250 + 205 in total. We will serve its links together with the second mark, a contradiction.

A leaf deletion leaves ≤ 128 or ≤ 173. In two components its link crosses, so use the other component. In one use the marked tool through 128. Above 128 only one mark was lost, leaving at least four low marks. Failure puts the three positions together in a piece by inheritance, with at least four marks including a joining incidence if needed. Hence F ≤ 83 and the tool works. A degree-two deletion leaves ≤ 83 or ≤ 128. Above 94 only one mark was lost, leaving at least six. Every residual component touches a link, by original connectivity. Use the 94 or 128 bound of §2, respectively. See `SeenAll.lean` and `BadTwo.lean`.

**Incompatible triple.** On at most j − 3 and M − 3 edges, three pairwise incompatible low points of a connected cut-free input at F ≤ 83 force a single edge. Indeed the tool makes them pairwise adjacent. Off a common edge deleting two isolates the third, giving E ≤ 83 + 65 − 205 < 0. On a common edge this assertion holds through F ≤ 106. With one leaf and two degree-two corners, deleting a corner loses the leaf and leaves the other corner unavailable, impossible since

    106 + 657 − 160 − 180 = 423 < 250 + 205.

With all three of degree two the deletion leaves the other two unavailable and no extra isolate by the same calculation. The 424 bound puts them in a component with exactly two marks. The other two marks must occupy another component. Both links are internal, so the deleted point was a cut. Two leaves on a common edge give a single edge.

**Disjoint supports.** In a connected cut-free input at F ≤ 107 and at most j,M edges, distinct leaf supports cannot share a corner. Deleting it would cost two extra isolates, giving E ≤ 107 + 657 − 160 − 180 − 410 = 14. Every lost edge has a surviving point since these are all the extra isolates and lie on different supports. All marks can be taken, contradicting the drop.

## 5. Four unavailable positions

We need two reductions for connected inputs R whose sufficient list consists of four unavailable low marks. In both assume m(R) ≤ M − 3. In the second also assume fewer than j edges. The index j is always the induction index.

**Four distinct independent marks.** Suppose E(R) ≤ 605 and no two are adjacent. Add any three as a triple. This raises t by one and stays linear and subcubic with the fourth mark low. Two marks now suffice. Keep the fourth mark r and one point of the new triple. To see that some choice works, use the subfamily criterion. A subfamily omitting the new triple still counts the other old marks as boundary positions when present. A violating subfamily containing the new triple must omit r and have all contacts to its complement at the one chosen point. If two different choices failed, the union of their two violating subfamilies would have no contacts to its complement since either possible contact is in both subfamilies. The union still omits r, contradicting connectivity. See `NewPins.lean`. If no F7 arises, then in an earlier marked system

    E' ≤ E(R) + 45 − 657 + 6 ≤ −1,

impossible. Thus every addition creates F7.

We give the combinatorial argument in full. For each old triple containing a mark draw its other two points as an edge coloured by the mark. This simple subcubic graph is properly edge-coloured with at most two edges per colour. For each of the four additions choose an F7 witness. All four other points of the witness are unmarked, since each is adjacent to a mark by an old triple. If the addition is a side, its witness gives a three-edge star of those colours. The outer ends have degree at most two in the graph because they share the old unmarked opposite side. If the addition is a spoke, the other spokes and the two sides give a four-cycle with the three colours, one repeated on opposite edges. The four witnesses have different colour sets.

A cycle meeting a chosen star in edges uses two of its edges. Two distinct cycles doing this use different pairs of ends (each end has at most one remaining neighbour). The shared end therefore forces a common second neighbour for all three ends. This is a whole K(2,3) component, leaving at most two edges elsewhere. All witnesses would be in this component. Its two rows of three colours, one column per end, either use the same colour set or, up to symmetries, are ABC with BAD or with DAB. Indeed the common colours cannot align. In the equal-set case only one colour set is witnessed. With BAD no four-cycle uses exactly three colours, and with DAB every three-colour cycle repeats a row's set. This is impossible.

Distinct chosen stars have disjoint edges since their ends have degree at most two. Thus there are at most two stars. With one star, two cycles would avoid it and need at least six distinct edges among the remaining five. With two stars each of the two cycles uses a different star and both remaining edges. Those two edges form a path whose ends are then ends of both stars, giving forbidden degree at least three at a star end. Hence there are four distinct four-cycles.

Their union is connected since two separate cycles exhaust the edge budget. Its binary cycle space has dimension e − v + 1 for e edges and v vertices, by a spanning tree. The subspace of even-cardinality edge sets therein has dimension at least three since it contains four distinct nonzero vectors. But 2e ≤ 3v and e ≤ 8 imply dimension at most three. So all cycles have even length, the union is bipartite and e = v + 2. The bound e ≤ floor(v²/4) forces v = 6 and e = 8. Each part has size at least three, proving that the entire graph is K(3,3) with one missing edge.

Drop these eight triples. The four marked points and the four degree-three graph points disappear. Of the two ends of the missing edge, let s disappear too. One occurrence per surviving end suffices by the subfamily criterion. Either bipartition class of three points can be added to cover all lost triples. Thus

    E' ≤ E(R) − 8·160 − 26·45 + 3·657 − 205s.

Here eight triples cost 24 units of 45 and deleting four marks and adding two saves two more. At E(R) ≤ 605 the bound is 126 − 205s. Even at **622**, once all additions are separately known to force F7, it is 143 − 205s. Hence both ends survive and the drop must be exactly three. Either end is available, so adjoining just the other two points of its class suffices. This contradiction proves the assertion and the stronger last-step observation.

**Adjacent replacement.** Suppose E(R) ≤ 567, with marks i,k,g,h and triple ikp. Here g = h is allowed if that repeated point is a leaf. The point p is outside the list and used by every minimum. It has another incidence, since otherwise one could replace it by i. Replace ikp by ikq with q a new leaf. Removing ikp alone preserves t since even deleting i does so, and no old-size minimum after removal can use i or k, since it would also cover the original through an unavailable point. Thus the new T has t(R) + 1. Linearity and F7-freeness persist. Mark p in addition to the old four marks. Loss of the old triple in any shadow deletion can only split a part into parts with surviving endpoints of that triple, all marked, and the fresh leaf attaches to at least one of i,k. The five marks are low and sufficient. By the packing rule in §1,

    E(T) ≤ E(R) + 162 + 45 − 657 = E(R) − 450 ≤ 117.

The proof that J does not decrease is worth spelling out. Map q to p, fixing all old points. This maps triples bijectively back to the old triples and preserves incidences. Any conflict between two selected old points projects to an old conflict. A violation of eligibility at an old degree-two selection other than p would likewise project, since the selected point has a singleton fibre. If p was selected, it is now a leaf. This is `Collapse.lean`.

**A connected replacement, also through 622 for distinct marks.** Drop the duplicate if g = h, saving 45. In either case shift the mark i to q. If a subfamily contains ikq it counts q and k, otherwise i if needed is a contact with that edge. Put X = {g,h}, counting distinct labels. The total number of marks is |X| + 3. We have E(T) ≤ 117 at the stated bound 567, and ≤ 72 if |X| = 1. With four distinct old marks and E(R) ≤ 622 use E(T) ≤ 172.

Assume T connected. A cut-free T would have F ≤ E(R) − 585, negative through 567 and at most 37 through 622. If T has a cut, split. Request p and q as singletons and also a hit on X. These cannot all be met. Removing q from such a minimum would cover R through an unavailable point. But a minimum of R with q adjoined serves p,q and all joins. Its restrictions are piece minima. Thus a localized unservable deficient sublist must contain X. The leaf triple belongs to a piece since q survives. That piece has capacity one because q and k are marked and incompatible. Add the q request to the sublist if necessary, retaining deficiency and impossibility. Count also the unused mark k there.

For h ≥ 2 with t joining requests in this sublist we now have

    u ≥ h + |X| + 2t,       t ≥ h − 3.

When t = 0 add at least one further joining incidence per touched piece. At h = 2 there can be no join. The piece needs ≥ |X| + 3 marks and costs at least 115 if |X| = 1 or 160 if |X| = 2. In the latter case at the extended bound it has F ≤ 37, and q is incompatible in that piece with every point of X. At h = 3 without a join one piece needs ≥ |X| + 4 marks while two need ≥ |X| + 5. With a join at least two pieces and ≥ |X| + 5 marks are needed. All exceed the budgets by (2). At h ≥ 4 we have u ≥ 3h + |X| − 6. The only possibility is |X| = 2, h = 4, u = 8 on three capacity-one pieces. Counting k exhausts their marks, so by connectivity these are all pieces with one join. Each F ≤ 32 and E(T) ≥ 165. This completes the connected cases. See `Shifted.lean`, `FixedCost.lean`, `ReplaceCost.lean`.

**A disconnected replacement.** At most two components are possible since at most five marks suffice. One contains q and both its corners. The other contains p by original connectivity. Through E(T) ≤ 172 all points are available on each side. In the first side q is incompatible with every old mark there, and in the second p is incompatible with every old mark there. Otherwise combine with a minimum on the other side through p or q, respectively, and drop q. Each side has at least two distinct marks, including one old mark besides the distinguished point. By splitting each costs at least 25, leaving ≤ 147 on the other. Inheritance with the shift from i to q proves both sides cut-free and gives

    F₁ + F₂ ≤ E(R) − 495.

Dropping a duplicate saves 45 also on the mark count, so the same inequality holds either way. Through 567 this is the required outcome. See `Halves.lean` and `OnSides.lean`.

## 6. Removing a support and completing the primary induction

Let K be connected cut-free with a leaf u and degree-two corners v,w. We do the primary case f = F(K) ≤ 29 at j edges and record the alternatives also for f ≤ 52 at most M − 3 edges after that induction. The initial estimate works at f ≤ 107 and m(K) ≤ min(j,M). Write vP,wQ for the other edges. Remove u,v,w to give R. Both corners suffice on return, and at most one point of the support was packed. With s additional isolates,

    E(R) ≤ f + 2·657 − 3·162 + 2 − 7·45 − 205s = f + 515 − 205s.

The drop is two since reducing this bound by 657 is impossible. All surviving positions of P,Q are unavailable, since otherwise one corner would suffice. Each component costs at least 379 by §4. An additional isolate would occur twice in P,Q, since any old leaf here would give intersecting supports. It would cost at least 250, leaving at most 372. An empty residue would lose at least three extra positions with at least four incidences, also too costly. Thus R is connected and all four occurrences survive.

For f ≤ 52 the adjacent case of §5 gives two cut-free systems with incompatible low pairs, with sum of values at most f + 20. This is impossible for f ≤ 29 by the earlier primary claims (each costs at least 25). Four distinct nonadjacent positions are impossible by §5. The repeated position case remains.

Write P = {y,x}, Q = {y,z}. Then y is a leaf in R and y,x,z are pairwise nonadjacent if the adjacent case did not apply. Add yxz, leaving y of degree two. This raises t by one. Any two of its positions now suffice as marks by the old sufficiency. If F7 does not arise the added triple would give an earlier noncubic system with two marks and E at most f + 515 + 45 − 657 + 6 < 0 by the calculation in §5. Thus it forces F7. If x,z are also leaves, the addition must be a side. Delete the centre of this F7 from R with the three leaves, leaving the three opposite points on their common edge. They suffice as marks and the residue is connected. The four lost points are pairwise at distance at most two. Hence

    E' ≤ f + 515 − 4·162 + 2 − 10·45 + 657 = f + 76.

The drop is one. The three remaining marks are mutually incompatible, since a compatible pair allows restoring just the third old leaf to get a minimum through an unavailable point. Inheritance gives a cut-free residue with F' ≤ f + 31 ≤ 83. By §4 it is a single edge, giving (10,7,4) on reversal.

Otherwise choose x of degree two in R (interchanging the roles of the corners if necessary). If yxz is a spoke take its centre, necessarily different from y. If a side, either degree-two choice works. Delete x from R to give T, preserving t by unavailability. First drop the extra copy of y among the marks of R. This keeps the same marked positions and saves 45. Take as demands the links at x, together with O = {y,z}. In total the four lost points u,v,w,x are pairwise at distance at most two in K. Thus with s extra isolates in this second deletion,

    E(T) ≤ f + 2·657 − 4·162 + 2 − 11·45 − 205s = f + 173 − 205s.

The leaf y survives by nonadjacency, so E(T) ≥ 25 by splitting and the earlier primary claims. Thus s = 0. We have exactly six marks on three disjoint pairs, each internally nonadjacent by linearity and the choice of x,y,z. No minimum of T meets all three, since that would cover R through an unavailable position. Every point of T is available. Indeed an unavailable y would cost at least 250. Deleting any other unavailable point costs at least 205, cannot isolate y and would leave at most 20 against the required 25.

There are at most two components. In the added-side case two surviving spokes and the opposite side keep y,z with both endpoints of the deleted spoke. A separate component would need both endpoints of the other link for sufficiency and attach only through x in K, a cut. In the added-spoke case the two surviving sides contain all four link endpoints, one from each link per side, and y,z on opposite sides. Thus with two components both links cross and y,z are separated.

For two components the three marked positions on each side must be mutually incompatible, since otherwise two demands can be served there and one opposite. Each side costs at least 97 as a smaller cost would give inheritance, then F < 52 and the single-edge conclusion of §4. Thus each costs at most 128. Now inheritance and F ≤ 83 yield two single edges, giving an atom on reversal.

If T is connected without a cut it has a leaf and F(T) ≤ f + 173 − 180 = f − 7. This is impossible at f ≤ 29 and gives one alternative in the extended range.

If T has a cut, split, using availability. Apply (2) and localization to the three pairs and all joins. Every piece has at least one joining incidence.

* For h ≥ 4 we have u ≥ 3h − 3, costing at least 45(h − 1) + 25(h − 1) ≥ 210, beyond the primary budget 202. Up to 225 only h = 4, u = 9, k = 3 with all capacities one is possible. Thus the four demands are all originals and one join. No further incidence is possible. Connectivity leaves exactly these three pieces, each with an incompatible low pair, with sum of F values ≤ f + 173 − 135 = f + 38.
* At h = 3 there are at most two pieces and seven marks by (2). A join together with two other requests consumes at least seven. This forces all marks accounted for on the touched pieces, whereas the whole split has at least nine. Indeed every join touching those pieces must then be selected, leaving no connection to an untouched piece. Without a join the three originals and joining incidences need at least 6 + k marks. Hence k = 1 and u ≥ 7. Those occurrences cost at least 225. The leaf y inside that piece costs at least 25 more.
* At h = 2 the one piece C must hold two pairs, hence at least five marks. This gives F(C) ≤ f + 38 ≤ 90. If F(C) ≤ 83 the second tool bound serves the pairs, a contradiction. Otherwise its cost is at least 219, forcing y inside it as no outside piece can now pay for a leaf. This is possible only in the extended range. Choose a pair missing y, and an endpoint different from y of the other pair. They form a failed prescription in C, since a success would solve both requests. The tool construction gives a smaller cut-free system with two leaves, the old y and the fresh leaf. It has at most m(K) − 3 edges and F ≤ f + 38 − 59 = f − 21.

The six-mark argument and its reversals appear in `Strip.lean` through `Primary.lean`. In particular `Prior.light` isolates the order-ten input used by the primary induction.

Here the small cut-free leaf cases with parameters (10,7,4) are exactly the two one-leaf entries in the unrestricted finite census. Each has just one eligible point and F = 25. This completes claim 2 of the primary induction. Claim 3 follows from claims 1 and 2. Henceforth use j = M + 1 in all the auxiliary lemmas with the separate M margins retained.

## 7. Low table through 52

For a connected cut-free system with m ≤ M − 3 and F ≤ 52 having a leaf or an incompatible pair of low points, the following are necessary bounds.

| n | m | t | J at most | F at least | η at least |
|---:|---:|---:|---:|---:|---:|
|3|1|1|1|52|5|
|10|7|4|1|25|8|
|22|17|9|1|34|14|
|34|27|14|3|39|18|
|38|32|16|4|46|14|
|46|37|19|5|44|22|
|50|42|21|6|51|18|
|58|47|24|7|49|26|

Induct on the number of edges. Below 30 the primary claims suffice. A single edge gives the first row. For a leaf with two degree-two corners use §6. In its deferred two-leaf case the smaller system has value at most 31. The inductive table allows only an atom in this range, impossible since an atom has just one leaf.

If a leaf has a cubic corner delete that corner. In the absence of leaves delete an incompatible low pair. For a nonadjacent pair the residual E ≤ 52 + 67 = 119 on pairs alone is impossible by capacity. The other two cases cost at most f + 65 ≤ 117 and drop the cover size one, with no additional isolate beyond the lost leaf in the corner case. There remain two pairs and a singleton. We spell out a consequence also used later.

**Five marks at ≤ 117.** With at most M − 3 edges, a failure of this prescription at E ≤ 117 must have two components. A connected cut-free piece would cost 135 and §3 rules out a connected input with a cut. In two components there are two and three marks. At zero crossings take the singleton and a pair by the marked tool and meet the other pair opposite. At one crossing take the internal pair and the crossing position together and use the singleton opposite. Thus both pairs cross. The singleton must be incompatible with both crossing positions there and the opposite two positions must be incompatible. Coincidence of two required positions causes no problem since either can be served by availability. Inheritance then shows both components cut-free. Their F values sum to at most E − 45 and each is at least 25.

For the low table this gives two smaller systems with sum of values at most f + 20. The adjacent replacement has that same sum bound. Collect all the alternatives as follows, adding coordinates (n,m,t,J upper bound).

1. Add two smaller rows and (2,3,1,1). Their F values sum to ≤ f + 20, so each is ≤ f − 5. In the replacement case q added one point and the support removed three, with t(T) = t(K) − 1. The replacement preserves the old packing on surviving points. At most one selection was lost in any of these operations.
2. In the four-demand case of §6 add three rows and (4,6,2,1). Each F is ≤ f − 12. Restoring one join, two triples at x and the three at the support gives six triples in total. When all three pieces are atoms, reduce the J bound by one. The piece of y has only y eligible, while y was cubic in K. Its leaf edge survived the split.
3. In the cut-free T case add (4,5,2,1) to a smaller leaf row of value ≤ f − 7. The smaller row cannot be 10 or 22. Indeed the two links of x and {y,z} are three disjoint internally nonadjacent low pairs by the nonadjacencies and linearity. The finite checks on every cut-free leaf system at these sizes give a minimum hitting all three.

At 22 the complete unrestricted cut-free list shows that the eligible points are exactly the leaves, at most one. At 10 the same holds and only atoms have an incompatible low pair (check minima in the finite list). Apply this J bound at 22 and discard rows with lower F above 52. The resulting closure gives the displayed table. For clarity the two-row operation has possible inputs 10+10, 10+22, 10+34, 10+38, 10+46, 22+22 at the level of the F sum test, dropping outputs whose F bound exceeds 52. The closure calculation in the review scripts gives the individual rows and bounds. Only necessary conditions are asserted.

## 8. Medium range through 102

Let the input be connected, cut-free, m ≤ M − 5 and f = F ≤ 102. Except possibly for the three rows below,

1. a prescribed low point and an internally nonadjacent low pair can be served together,
2. nonadjacent degree-two points are compatible,
3. a low point incompatible with two distinct low partners is a leaf with these partners as corners. A degree-two corner of a leaf is compatible with every low point off its support. A leaf with a degree-two corner is also compatible with every low point off its support,
4. given two disjoint low pairs, some cross pair is compatible.

| n | m | t | least F for a possible exception | least F for failure of 1 |
|---:|---:|---:|---:|---:|
|8|5|3|86|86|
|20|15|8|93|97|
|32|25|13|98|98|

**Point and pair.** Failure via the tool produces a cut-free system with a leaf, two extra points, two extra triples and cover size one higher. The value is at most f − 59 ≤ 43 at m ≤ M − 3. Reversing rows 10,22,34 of the low table gives the displayed orders. At 32 we have f ≥ 39 + 59 = 98. At 8, J ≤ 2 by neighbourhood size, hence f ≥ 86. At 20 the input is obtained from a 22-point leaf system by deleting the leaf and a degree-two corner. Direct checking gives at most one eligible point there, hence f ≥ 97.

**Nonadjacent incompatible degree-two points.** Their deletion gives four pairs at E ≤ f + 67 ≤ 169 with no extra isolate. Apply (2) to the four pairs and all joins. For h ≥ 5 the cost is ≥ 190. For h = 4 it is ≥ 165, possible only on three capacity-one pieces with exactly eight occurrences. Thus the four pairs occupy all their marks with no joins, giving three whole components. The sum of their F values is at most f − 23 ≤ 79, so each is ≤ 29. By the primary claims they are atoms. Reversing gives (32,25,13) with f ≥ 3·25 + 23 = 98.

For h = 3 one piece costs at least 180, and two pieces would have just the six occurrences of three pairs. The fourth pair would be on separate components attached to the original only via one deleted point, a cut. At h = 2 two pairs are on a piece of four or five marks, of F at most 79. Serve them by the tool, contradicting localization.

**A degree-two point x with two different incompatible low partners y,z.** Outside the exceptions the partners share a triple e by 1. If x is on e, the common-edge argument of §4 applies through 106. In fact that argument with x as the first point needs only its incompatibilities with y and z. It gives degree one for x, impossible. Hence e survives deletion of x. A degree-two partner must be adjacent to x by 2, so both partners become leaves on e or were leaves already. If both were originally leaves, cut-freeness would force a single edge, contrary to x having degree two. Say y had degree two.

Delete x. Then y is marked and unavailable since any minimum containing it would extend by x, and x is available. We have

    E' ≤ f + 657 − 160 − 180 ≤ 419.

Deleting the unavailable marked y costs at least 250, and also isolates z for a further 205, impossible. Hence every degree-two point has at most one incompatible low partner. This shortcut is `Regular.one_partner` in `MidTwo.lean`. It also proves the assertion about a degree-two corner, since the leaf on that support is already an incompatible low partner.

**The central point is a leaf.** For a leaf with a degree-two corner, an incompatible low point off the support must be adjacent to this corner by 1. A second leaf is impossible by disjoint supports. Deleting the leaf and an incompatible degree-two point off its support would isolate the corner, giving

    E' ≤ 102 + 657 − 320 − 225 − 205 = 9.

Every lost edge has a survivor, and all marks can be taken. This is impossible.

For a leaf with cubic corners and two incompatible low partners remove the leaf and its edge. The two corners are sufficient marks and the residue is connected. Indeed in the original shadow minus one corner the leaf is pendant at the other, and the first corner still has edges joining it to the rest. Every minimum in the residue extends by the leaf, so neither corner nor either partner can occur in it. These four distinct unavailable low marks give

    E' ≤ f + 657 − 160 − 45 = f + 452 ≤ 554.

By 1 the two partners are already adjacent, including after deletion of the leaf. The adjacent replacement in §5 gives two cut-free systems with incompatible low pairs and total value ≤ f − 43 ≤ 59. Only 10 and 22 occur with at most one 22. The resulting input is (20,15,8) with f ≥ 93 or (32,25,13) with f ≥ 102. This proves 3. Finally, if two distinct low points were both incompatible with the same two distinct low partners, 3 would give two different triples sharing both partners. This violates linearity. This proves 4.
