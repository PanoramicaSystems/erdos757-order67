module

public import CycleJoin
public import OppositeCorner

/-! Pan Arabica Systems. Deleting the available anchor p also loses the leaf h. -/
@[expose] public section
open E757
namespace PA757.Cycles
variable {α : Type*} [DecidableEq α] {H : System α}
  {x y z w u v a b c d p q r t : α} {e f g : Finset α}

namespace Gap
variable [Infinite α]

abbrev rest (j : Gap H x y z) := del (room H x y z) {j.L.p}
abbrev nextMarks (j : Gap H x y z) := remark (room H x y z) j.rest j.L.marks
abbrev gone (j : Gap H x y z) := isolates (room H x y z) {j.L.p}

theorem ph (j : Gap H x y z) (hl : Low α H.card (H.card+1)) :
    ∃ a, {j.L.p,j.L.h,a} ∈ room H x y z ∧ deg H a = 2 := by
  obtain ⟨hne,e,he,hp,hh⟩ := adj_iff_incident.mp (j.adjacent hl)
  obtain ⟨a,-,-,rfl⟩ := exists_third j.allowed.inA.1 he hp hh hne
  have h := j.s.parity (rmSub _ _ _ _ he)
  rw [j.L.dp,j.L.outside.db] at h
  have h' := j.s.sd a
  exact ⟨a,he,by omega⟩

theorem lostH (j : Gap H x y z) (hl : Low α H.card (H.card+1)) :
    j.L.h ∈ j.gone := by
  obtain ⟨a,he,-⟩ := j.ph hl
  exact leaf_isolated j.leafH he (by simp) (by simp) (unequal_deg j.L.dp j.L.outside.db).symm

omit [Infinite α] in
theorem noPboth (j : Gap H x y z) (he : e ∈ room H x y z)
    (hu : j.L.u ∈ e) (hv : j.L.v ∈ e) : False := by
  have h := eq_of_two_common j.s.L (rmSub _ _ _ _ he) j.L.far
    (triple_ne j.s.L j.L.far).2.2 hu hv (by simp) (by simp)
  exact noX he (by rw [h]; simp)

omit [Infinite α] in
theorem if_lost (j : Gap H x y z) (ht : t ∈ j.L.P) (hn : t ∉ verts j.rest) :
    ∃ f ∈ room H x y z, t ∈ f ∧ j.L.p ∈ f := by
  obtain ⟨f,hf,htf⟩ := in_verts_iff.mp (j.survives (Finset.mem_union_left _ ht))
  exact ⟨f,hf,htf,by
    by_contra h
    exact hn (mem_verts_of_mem (mem_del_of_not_mem hf h) htf)⟩

theorem anyP (j : Gap H x y z) (hl : Low α H.card (H.card+1)) :
    ∃ t ∈ j.L.P, t ∈ verts j.rest := by
  by_contra! h
  obtain ⟨e,he,hu,hpe⟩ := j.if_lost (by simp [Wing.P]) (h j.L.u (by simp [Wing.P]))
  obtain ⟨f,hf,hv,hpf⟩ := j.if_lost (by simp [Wing.P]) (h j.L.v (by simp [Wing.P]))
  obtain ⟨a,ha,da⟩ := j.ph hl
  have away : ∀ t ∈ j.L.P, t ∉ ({j.L.p,j.L.h,a} : Finset α) := by
    intro t ht
    have hq : t ∉ j.L.Q := Finset.disjoint_left.mp (j.L.endpoints j.s) ht
    simp only [Wing.Q,Finset.mem_insert,Finset.mem_singleton,not_or] at hq
    simp [hq.1,hq.2,unequal_deg (j.L.cubicP ht) da]
  have hne : ({j.L.p,j.L.h,a} : Finset α) ≠ e :=
    fun hi => away j.L.u (by simp [Wing.P]) (hi.symm ▸ hu)
  rcases eq_of_two_of_deg (j.degreeUpper j.marks4.2.2.1) ha he (by simp)
    hpe hne hf hpf with h' | h'
  · exact away j.L.v (by simp [Wing.P]) (h' ▸ hv)
  · exact j.noPboth he hu (h' ▸ hv)

theorem pGood (j : Gap H x y z) (hl : Low α H.card (H.card+1)) :
    Available (room H x y z) j.L.p := j.allGood hl j.marks4.2.2.1

theorem unavailable (j : Gap H x y z) (hl : Low α H.card (H.card+1)) (ht : t ∈ j.L.P) :
    ¬Available j.rest t :=
  (j.pGood hl).forces_absence j.allowed.inA (j.cross ht (by simp [Wing.Q])).symm


omit [Infinite α] in
theorem rest_allowed (j : Gap H x y z) : Allowed j.rest := j.allowed.mono (del_subset _ _)

omit [Infinite α] in
theorem rest_suff (j : Gap H x y z) : Sufficient j.rest j.nextMarks :=
  j.sufficient.remark (del_subset _ _)

omit [Infinite α] in
theorem rest_m (j : Gap H x y z) : j.rest.card + 7 ≤ H.card := by
  rw [← j.m_small]
  exact Nat.add_le_add_right (Finset.card_le_card (del_subset _ _)) _

theorem rest_w (j : Gap H x y z) (hl : Low α H.card (H.card+1)) :
    weight j.rest j.nextMarks ≤ 1 + 2 * deg (room H x y z) j.L.p := by
  have ha := j.allowed.inA
  have hw := weight_remark_balance ha (del_subset _ {j.L.p}) j.L.marks
  rw [j.weightEq, single_loss_eq] at hw
  let V := verts (room H x y z) \ verts j.rest
  have hsub : ({j.L.p,j.L.h} : Finset α) ⊆ V := Finset.insert_subset_iff.mpr
    ⟨removed_subset (Finset.singleton_subset_iff.mpr j.old4.2.2.1) (by simp),
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp (j.lostH hl)).1⟩
  have h := Finset.sum_le_sum_of_subset (f := fun t => j.L.marks t + deg (room H x y z) t) hsub
  rw [Finset.sum_pair (unequal_deg j.L.dp j.L.outside.db)] at h
  have hp := j.L.marked.mpr j.marks4.2.2.1
  have hh := j.L.marked.mpr j.marks4.2.2.2
  have dh := j.leafH
  unfold V nextMarks rest at *
  omega

theorem rest_bounds (j : Gap H x y z) (hl : Low α H.card (H.card+1)) :
    let d := deg (room H x y z) j.L.p
    let t := ncomp j.rest
    let s := j.gone.card
    1 ≤ d ∧ d ≤ 2 ∧ 1 ≤ t ∧ 1 ≤ s ∧ t ≤ d ∧ t + s ≤ 2 * d ∧
      Excess j.rest j.nextMarks ≤ 31 - 8 * (s : ℤ) - 5 * (d : ℤ) + 2 * (t : ℤ) := by
  have hs := Finset.singleton_subset_iff.mpr j.old4.2.2.1
  have hn := (j.conn hl).single_count j.allowed.inA j.old4.2.2.1
  have hw := j.rest_w hl
  have hu := U_del j.allowed.inA (j.conn hl) hs
  rw [Finset.card_singleton,single_loss_eq] at hu
  have hu' := j.bound hl
  have ht := (available_iff j.allowed.inA).mp (j.pGood hl)
  have hpos : 1 ≤ ncomp j.rest := by
    obtain ⟨i,-,hi⟩ := j.anyP hl
    rw [ncomp_eq_card_comps]
    exact Finset.card_pos.mpr ⟨_,mem_comps.mpr ⟨i,hi,rfl⟩⟩
  refine ⟨one_le_deg j.old4.2.2.1,j.degreeUpper j.marks4.2.2.1,hpos,
    Finset.card_pos.mpr ⟨_,j.lostH hl⟩,?_,hn,?_⟩
  · have := j.rest_suff.two_le_weight
    omega
  · rw [Excess_eq]
    unfold gone rest at *
    omega

end Gap
end PA757.Cycles

