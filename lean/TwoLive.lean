import RestPrice
/- The only extra isolate is h. Both opposite positions survive and are unavailable.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys} {x y z w u v a b c d p q r t : ℝ} {e f g T : link}
namespace Gap
variable (j : Gap H x y z)
include j

theorem p_cases : deg (room H x y z) j.L.p = 1 ∨ deg (room H x y z) j.L.p = 2 := by
  have := one_le_deg j.old4.2.2.1
  have := j.degreeUpper j.marks4.2.2.1
  omega

theorem not_on_P (ht : t ∈ j.L.P) (da : deg H a = 2) :
    t ∉ ({j.L.p,j.L.h,a}:link) := by
  have nq : t ∉ j.L.Q := Finset.disjoint_left.mp (j.L.endpoints j.s) ht
  simp only [Wing.Q,Finset.mem_insert,Finset.mem_singleton,not_or] at nq
  simp [nq.1,nq.2,unequal_deg (j.L.cubicP ht) da]

theorem mark_P (ht : t ∈ j.L.P) (hr : t ∈ verts j.rest) : 0 < j.nextMarks t := by
  rw [nextMarks,remark_apply hr]
  exact (j.L.marked.mpr (Finset.mem_union_left _ ht)).trans_le (Nat.le_add_right _ _)

theorem two_floor (sub : j.L.P ⊆ verts j.rest) : 379 ≤ cost j.rest j.nextMarks := by
  have := j.rest_margin
  have hu : j.L.u ∈ j.L.P := by simp [Wing.P]
  have hv : j.L.v ∈ j.L.P := by simp [Wing.P]
  exact (j.s.root.light.bad_two j.s.root.prior j.rest_allowed j.rest_suff j.rest_low
    (by omega) (by omega) (sub hu) (sub hv) (triple_ne j.s.L j.L.far).2.2
    (j.mark_P hu (sub hu)) (j.mark_P hv (sub hv)) (j.unavailable hu) (j.unavailable hv)).1

theorem isolate : j.gone = {j.L.h} := by
  refine Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr j.lostH) ?_ |>.symm
  rw [Finset.card_singleton]
  have := j.rest_price
  have := j.s.root.v
  rcases j.p_cases with one|two
  · have lo := j.two_floor (by
      intro t ht
      by_contra no
      obtain ⟨e,he,te,pe⟩ := j.if_lost ht no
      obtain ⟨a,ha,da⟩ := j.ph
      exact j.not_on_P ht da (leaf_only one ha (by simp) he pe ▸ te))
    omega
  obtain ⟨t,ht,hv⟩ := j.anyP
  have := j.rest_margin
  have := avail_cost j.s.root.prior j.rest_allowed j.rest_suff (by omega) hv (j.unavailable ht)
  have := j.mark_P ht hv
  have := one_le_deg hv
  omega

theorem vanish : verts (room H x y z) \ verts j.rest = {j.L.p,j.L.h} := by
  have h := removed_count (Finset.singleton_subset_iff.mpr j.old4.2.2.1)
  rw [Finset.card_singleton] at h
  have sub : ({j.L.p,j.L.h}:link) ⊆ verts (room H x y z) \ verts j.rest :=
    Finset.insert_subset_iff.mpr
    ⟨removed_subset (Finset.singleton_subset_iff.mpr j.old4.2.2.1) (by simp),
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp j.lostH).1⟩
  exact (Finset.eq_of_subset_of_card_le sub
    (by rw [Finset.card_pair (unequal_deg j.L.dp j.L.outside.db)]
        change (_ : ℕ) = 1 + j.gone.card at h
        rw [j.isolate,Finset.card_singleton] at h
        exact h.le)).symm

theorem keep (ht : t ∈ verts (room H x y z)) (nh : t ∉ j.L.Q) : t ∈ verts j.rest :=
  Classical.byContradiction fun h => nh (by change t ∈ ({j.L.p,j.L.h}:link);rw [← j.vanish];exact Finset.mem_sdiff.mpr ⟨ht,h⟩)

theorem bothP : j.L.P ⊆ verts j.rest := fun _ ht =>
  j.keep (j.survives (Finset.mem_union_left _ ht)) (Finset.disjoint_left.mp (j.L.endpoints j.s) ht)

theorem rest_cap : cost j.rest j.nextMarks + 45*deg (room H x y z) j.L.p ≤ 521 := by
  have h := j.rest_price
  rw [j.isolate,Finset.card_singleton] at h
  have := j.s.root.v
  omega
end Gap

#print axioms Gap.bothP
end PA757.Review.Psi.Rings

