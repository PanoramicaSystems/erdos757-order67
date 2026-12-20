import CutBound
import NonadjCut
import PairE
import OPL.Liu757.Final

/-!
Closed results for the low-slack questions. No input concerning a
three-point separator, T*, or a realizability classification.
-/
namespace Descent
open Liu757 OpenProblemsLab.HY

private theorem lbound {E : Family ℕ} (q : InQ E) :
    9 * τ E ≤ 3 * (verts E).card + E.card :=
  Liu757.transversal_bound q

/-- Three unavailable points force at least seven units of slack (F3). -/
theorem forced_three {E : Family ℕ} {x y z : ℕ} (q : InQ E)
    (hx : x ∈ verts E) (hy : y ∈ verts E) (hz : z ∈ verts E)
    (nd : [x,y,z].Nodup)
    (bx : ¬ Available E x) (byy : ¬ Available E y) (bz : ¬ Available E z) :
    9 * τ E + 7 ≤ 3 * (verts E).card + E.card :=
  three_bad lbound Liu757.propositionFour q hx hy hz nd bx byy bz

/-- Open Problems Lab PAIR-E. -/
theorem pair_e {E : Family ℕ} {x y : ℕ} (q : InQ E)
    (s : 3 * (verts E).card + E.card = 9 * τ E + 1)
    (hx : x ∈ verts E) (hy : y ∈ verts E) (ne : x ≠ y) (nc : ∀ e ∈ E, x ∈ e → y ∉ e) :
    Compatible E x y :=
  pair_e_from lbound Liu757.propositionFour q s hx hy ne nc

theorem overlap_strict {A B : Family ℕ} (q : InQ (A ∪ B)) (d : Disjoint A B)
    (small : (verts A ∩ verts B).card ≤ 2) (pos : 0 < (verts A ∩ verts B).card) :
    9 * τ (A ∪ B) < 3 * (verts (A ∪ B)).card + (A ∪ B).card :=
  cut_strict lbound Liu757.propositionFour q d small pos

theorem nonadjacent_split {A B : Family ℕ} {x y : ℕ} (q : InQ (A ∪ B)) (d : Disjoint A B)
    (xy : verts A ∩ verts B = {x,y}) (ne : x ≠ y) (nc : ∀ e ∈ A ∪ B, x ∈ e → y ∉ e) :
    9 * τ (A ∪ B) + 2 ≤ 3 * (verts (A ∪ B)).card + (A ∪ B).card :=
  split_nonadj_from lbound Liu757.propositionFour pair_e q d xy ne nc

theorem fixed_cut_bound {E : Family ℕ} {V : Finset ℕ}
    (q : InQ E) (ground : verts E ⊆ V) (cut : FixedCut E V) :
    9 * τ E + 3 ≤ 4 * V.card :=
  cut_bound_from lbound Liu757.propositionFour q ground cut

end Descent

#print axioms Descent.forced_three
#print axioms Descent.pair_e
#print axioms Descent.overlap_strict
#print axioms Descent.nonadjacent_split
#print axioms Descent.fixed_cut_bound
