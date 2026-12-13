module

public import CycleLoss

/-! Pan Arabica Systems. The distinguished anchor must already be a leaf. -/
@[expose] public section
open E757
namespace PA757.Cycles
variable {α : Type*} [DecidableEq α] {H : System α}
  {x y z w u v a b c d p q r t : α} {e f g : Finset α}

namespace Gap
variable [Infinite α]

theorem oneLost (j : Gap H x y z) (hl : Low α H.card (H.card+1)) :
    j.gone.card = 1 := by
  obtain ⟨t,ht,hv⟩ := j.anyP hl
  have hm := j.rest_m
  have h : Excess j.rest j.nextMarks ≥ 11 := by
    by_contra! h
    exact j.unavailable hl ht (j.s.root.earlier.available_global j.rest_allowed
      j.rest_suff (by omega) (by omega) hv)
  obtain ⟨-,h2,h3,h4,h5,h6,h7⟩ := j.rest_bounds hl
  omega

theorem bothP (j : Gap H x y z) (hl : Low α H.card (H.card+1))
    (ht : t ∈ j.L.P) : t ∈ verts j.rest := by
  by_contra hn
  have nq : t ∉ j.L.Q := Finset.disjoint_left.mp (j.L.endpoints j.s) ht
  simp only [Wing.Q,Finset.mem_insert,Finset.mem_singleton,not_or] at nq
  have ht' : t ∈ j.gone := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨j.survives (Finset.mem_union_left _ ht),hn⟩,by simp [nq.1]⟩
  exact nq.2 (Finset.card_le_one.mp (j.oneLost hl).le _ ht' _ (j.lostH hl))

theorem cost (j : Gap H x y z) (hl : Low α H.card (H.card+1)) :
    19 ≤ Excess j.rest j.nextMarks := by
  have hm := j.rest_m
  have hu := j.bothP hl (t := j.L.u) (by simp [Wing.P])
  have hv := j.bothP hl (t := j.L.v) (by simp [Wing.P])
  have hd := deg_mono (del_subset (room H x y z) {j.L.p})
  exact hl.expensive j.s.root.earlier j.rest_allowed j.rest_suff (by omega) (by omega)
    hu hv (triple_ne j.s.L j.L.far).2.2
    (surviving_mark hu (j.L.marked.mpr j.marks4.1))
    (surviving_mark hv (j.L.marked.mpr j.marks4.2.1))
    ((hd _).trans (j.degreeUpper j.marks4.1))
    ((hd _).trans (j.degreeUpper j.marks4.2.1))
    (j.unavailable hl (by simp [Wing.P])) (j.unavailable hl (by simp [Wing.P]))

theorem forced (j : Gap H x y z) (hl : Low α H.card (H.card+1)) :
    deg (room H x y z) j.L.p = 1 ∧ ncomp j.rest = 1 ∧ Excess j.rest j.nextMarks ≤ 20 := by
  have h := j.cost hl
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := j.rest_bounds hl
  omega

theorem qLeaf (j : Gap H x y z) (hl : Low α H.card (H.card+1)) :
    deg (room H x y z) j.R.p = 1 := by
  rw [room_symm]
  exact (j.rev.forced hl).1

theorem qInP (j : Gap H x y z) (hl : Low α H.card (H.card+1)) : j.R.p ∈ j.L.P := by
  have h := j.rev.anchorDegree j.rev.marks4.2.2.1
  change deg (del H {x}) j.R.p = deg (room H z y x) j.R.p + 1 at h
  rw [room_symm,j.qLeaf hl] at h
  have hx : x ≠ j.R.p := j.rev.beyond j.rev.marks4.2.2.1
  have ha : (adjGraph H).Adj x j.R.p := by
    by_contra hn
    rw [nonneighbor_loss hx hn,j.R.dp] at h
    omega
  obtain ⟨-,e,he,hxe,hqe⟩ := adj_iff_incident.mp ha
  rcases j.L.classify j.s he hxe with h'|h'|h' <;> rw [h'] at hqe
  · exact (j.L.outside.not_mem j.R.dp hx hqe).elim
  · simp [hx.symm,j.pq.symm,(triple_ne j.s.L j.R.near).2.2.symm] at hqe
  · exact (Finset.mem_insert.mp hqe).resolve_left hx.symm

end Gap
end PA757.Cycles

