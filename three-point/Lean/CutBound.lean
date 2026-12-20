import SmallCut
import FixedCut

namespace Descent
open Liu757 OpenProblemsLab.HY

/-- The two-section lives on the original, possibly larger, vertex set V. -/
theorem cut_bound_from
    (bound : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
    (prop4 : PropFour ℕ) {E : Family ℕ} {V : Finset ℕ}
    (q : InQ E) (ground : verts E ⊆ V) (cut : FixedCut E V) :
    9 * τ E + 3 ≤ 4 * V.card := by
  have nz : 0 < V.card := by
    obtain ⟨_,_,sub,_,hx,_⟩ := cut
    exact Finset.card_pos.mpr (hx.mono sub)
  rcases E.eq_empty_or_nonempty with h|hn
  · rw [h,tau_empty]
    omega
  have gap := q.gap E (Finset.Subset.refl _) hn
  have budget := bound q
  have v := Finset.card_le_card ground
  by_contra! fail
  have full : verts E = V := Finset.eq_of_subset_of_card_le ground (by omega)
  subst V
  obtain ⟨A,B,rfl,d,ha,hb,small⟩ := partition_of_cut q cut
  by_cases pos : 0 < (verts A ∩ verts B).card
  · have strict := cut_strict bound prop4 q d small pos
    omega
  have ga := q.gap A Finset.subset_union_left ha
  have gb := q.gap B Finset.subset_union_right hb
  have eq := Finset.card_union_add_card_inter (verts A) (verts B)
  rw [verts_union,Finset.card_union_of_disjoint d] at budget
  rw [verts_union] at fail
  omega

end Descent
