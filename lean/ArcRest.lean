import ArcJoin
/- CycleLoss with availability forced by the extra isolate.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys}
  {x y z w u v a b c d p q r t : ℝ} {e f g : link}

namespace Gap


noncomputable abbrev rest (j : Gap H x y z) := del (room H x y z) {j.L.p}
noncomputable abbrev nextMarks (j : Gap H x y z) := remark (room H x y z) j.rest j.L.marks
noncomputable abbrev gone (j : Gap H x y z) := isolates (room H x y z) {j.L.p}

theorem ph (j : Gap H x y z) :
    ∃ a, {j.L.p,j.L.h,a} ∈ room H x y z ∧ deg H a = 2 := by
  obtain ⟨hne,e,he,hp,hh⟩ := adj_iff_incident.mp (j.adjacent)
  obtain ⟨a,-,-,rfl⟩ := exists_third j.allowed.inA.1 he hp hh hne
  have h := j.s.parity (rmSub _ _ _ _ he)
  rw [tone_three j.s j.L.dp,tone_low j.s j.L.outside.flip] at h
  have hh : deg H a = 2 := by
    unfold tone at h
    split at h
    next hcond => exact hcond.1
    next => omega
  exact ⟨a,he,hh⟩

theorem lostH (j : Gap H x y z) :
    j.L.h ∈ j.gone := by
  obtain ⟨a,he,-⟩ := j.ph
  exact leaf_isolated j.leafH he (by simp) (by simp) (unequal_deg j.L.dp j.L.outside.db).symm

theorem noPboth (j : Gap H x y z) (he : e ∈ room H x y z)
    (hu : j.L.u ∈ e) (hv : j.L.v ∈ e) : False := by
  have h := eq_of_two_common j.s.L (rmSub _ _ _ _ he) j.L.far
    (triple_ne j.s.L j.L.far).2.2 hu hv (by simp) (by simp)
  exact noX he (by rw [h]; simp)

theorem if_lost (j : Gap H x y z) (ht : t ∈ j.L.P) (hn : t ∉ verts j.rest) :
    ∃ f ∈ room H x y z, t ∈ f ∧ j.L.p ∈ f := by
  obtain ⟨f,hf,htf⟩ := in_verts_iff.mp (j.survives (Finset.mem_union_left _ ht))
  exact ⟨f,hf,htf,by
    by_contra h
    exact hn (mem_verts_of_mem (mem_del_of_not_mem hf h) htf)⟩

theorem anyP (j : Gap H x y z) :
    ∃ t ∈ j.L.P, t ∈ verts j.rest := by
  by_contra! h
  obtain ⟨e,he,hu,hpe⟩ := j.if_lost (by simp [Wing.P]) (h j.L.u (by simp [Wing.P]))
  obtain ⟨f,hf,hv,hpf⟩ := j.if_lost (by simp [Wing.P]) (h j.L.v (by simp [Wing.P]))
  obtain ⟨a,ha,da⟩ := j.ph
  have away : ∀ t ∈ j.L.P, t ∉ ({j.L.p,j.L.h,a} : link) := by
    intro t ht
    have hq : t ∉ j.L.Q := Finset.disjoint_left.mp (j.L.endpoints j.s) ht
    simp only [Wing.Q,Finset.mem_insert,Finset.mem_singleton,not_or] at hq
    simp [hq.1,hq.2,unequal_deg (j.L.cubicP ht) da]
  have hne : ({j.L.p,j.L.h,a} : link) ≠ e :=
    fun hi => away j.L.u (by simp [Wing.P]) (hi.symm ▸ hu)
  rcases eq_of_two_of_deg (j.degreeUpper j.marks4.2.2.1) ha he (by simp)
    hpe hne hf hpf with h' | h'
  · exact away j.L.v (by simp [Wing.P]) (h' ▸ hv)
  · exact j.noPboth he hu (h' ▸ hv)

theorem pGood (j : Gap H x y z) :
    Available (room H x y z) j.L.p := by
  by_contra no
  have := j.margin
  have := avail_cost j.s.root.prior j.allowed j.sufficient (by omega) j.old4.2.2.1 no
  have := j.L.marked.mpr j.marks4.2.2.1
  have := one_le_deg j.old4.2.2.1
  have lo := Finset.card_pos.mpr (show j.gone.Nonempty from ⟨_,j.lostH⟩)
  have := j.budget
  unfold gone at lo
  omega

theorem unavailable (j : Gap H x y z) (ht : t ∈ j.L.P) :
    ¬Available j.rest t :=
  (j.pGood).forces_absence j.allowed.inA (j.cross ht (by simp [Wing.Q])).symm


theorem rest_allowed (j : Gap H x y z) : Allowed j.rest := j.allowed.mono (del_subset _ _)

theorem rest_suff (j : Gap H x y z) : Sufficient j.rest j.nextMarks :=
  j.sufficient.remark (del_subset _ _)

theorem rest_m (j : Gap H x y z) : j.rest.card + 7 ≤ H.card := by
  rw [← j.m_small]
  exact Nat.add_le_add_right (Finset.card_le_card (del_subset _ _)) _

theorem rest_w (j : Gap H x y z) :
    weight j.rest j.nextMarks ≤ 1 + 2 * deg (room H x y z) j.L.p := by
  have ha := j.allowed.inA
  have hw := weight_remark_balance ha (del_subset _ {j.L.p}) j.L.marks
  rw [j.weightEq, single_loss_eq] at hw
  let V := verts (room H x y z) \ verts j.rest
  have hsub : ({j.L.p,j.L.h} : link) ⊆ V := Finset.insert_subset_iff.mpr
    ⟨removed_subset (Finset.singleton_subset_iff.mpr j.old4.2.2.1) (by simp),
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp (j.lostH)).1⟩
  have h := Finset.sum_le_sum_of_subset (f := fun t => j.L.marks t + deg (room H x y z) t) hsub
  rw [Finset.sum_pair (unequal_deg j.L.dp j.L.outside.db)] at h
  have hp := j.L.marked.mpr j.marks4.2.2.1
  have hh := j.L.marked.mpr j.marks4.2.2.2
  have dh := j.leafH
  unfold V nextMarks rest at *
  omega


end Gap

#print axioms Gap.unavailable
end PA757.Review.Psi.Rings

