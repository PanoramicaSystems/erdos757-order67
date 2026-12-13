import ArcLoss
/- The exact cost and the incompatibilities. Adapted from CycleBudget and CycleComponent.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys}
  {x y z w u v a b c d p q r t : ℝ} {e f g : link}

namespace Gap

theorem two (j : Gap H x y z) : ncomp (room H x y z) ≤ 2 := by
  have h := j.sufficient.two_le_weight
  rw [j.weightEq] at h
  omega

theorem tau_le (j : Gap H x y z) :
    tau (del H {z}) ≤ tau (room H x y z) + 2 := by
  have ha := j.s.root.a.inA.mono (del_subset H {z})
  have h1 := tau_le_tau_del_add_one ha.edges_nonempty x
  have h2 := tau_le_tau_del_add_one (ha.mono (del_subset _ {x})).edges_nonempty y
  exact h1.trans (Nat.add_le_add_right h2 1)


theorem cost_upper (j : Gap H x y z) :
    cost (room H x y z) j.L.marks ≤ val H + 306 ∧
      tau (del H {z}) = tau (room H x y z) + 2 := by
  have n := j.n_eq
  have m := j.m_small
  have t := j.dropZ.tau_eq
  have r := j.tau_le
  have pack := j.pack
  have w := j.weightEq
  have sz := j.margin
  have hv := j.s.root.v
  have hh := j.s.root.prior.nonneg j.allowed j.sufficient (by omega)
  unfold val cost at *
  omega

theorem tau_eq (j : Gap H x y z) :
    tau (del H {z}) = tau (room H x y z) + 2 := j.cost_upper.2

theorem budget (j : Gap H x y z) : cost (room H x y z) j.L.marks ≤ 323 := by
  have := j.cost_upper.1
  have := j.s.root.v
  omega

theorem no_extend (j : Gap H x y z) {T : link}
    (hm : IsTauSet (room H x y z) T) (i : ℝ)
    (h : ∀ f ∈ del H {z}, f ∉ room H x y z → (f ∩ insert i T).Nonempty) : False := by
  have ht : IsTransversal (del H {z}) (insert i T) := by
    intro f hf
    by_cases hfr : f ∈ room H x y z
    · exact isTransversal_mono (Finset.subset_insert i T) hm.1 f hfr
    · exact h f hf hfr
  have hle := (tau_le_card ht).trans (Finset.card_insert_le i T)
  rw [j.tau_eq,hm.2] at hle
  omega


theorem cross (j : Gap H x y z) (ht : t ∈ j.L.P) (hr : r ∈ j.L.Q) :
    Incomp (room H x y z) t r := by
  rintro T hT ⟨htT,hrT⟩
  have ht' : t ∈ ({x,j.L.u,j.L.v} : link) := Finset.mem_insert_of_mem ht
  rcases Finset.mem_insert.mp hr with h|h
  · rw [h] at hrT
    apply j.no_extend hT j.L.a
    intro f hf hn
    rcases j.lost hf hn with he|he|he|he <;> rw [he]
    · exact ⟨j.L.a,by simp⟩
    · exact ⟨j.L.p,Finset.mem_inter.mpr ⟨by simp,Finset.mem_insert_of_mem hrT⟩⟩
    · exact ⟨t,Finset.mem_inter.mpr ⟨ht',Finset.mem_insert_of_mem htT⟩⟩
    · exact ⟨j.L.a,by simp⟩
  · rw [Finset.mem_singleton.mp h] at hrT
    apply j.no_extend hT y
    intro f hf hn
    rcases j.lost hf hn with he|he|he|he <;> rw [he]
    · exact ⟨j.L.h,Finset.mem_inter.mpr ⟨by simp,Finset.mem_insert_of_mem hrT⟩⟩
    · exact ⟨y,by simp⟩
    · exact ⟨t,Finset.mem_inter.mpr ⟨ht',Finset.mem_insert_of_mem htT⟩⟩
    · exact ⟨y,by simp⟩

theorem one_bad (j : Gap H x y z)
    (ht : t ∈ j.L.anchors) (hr : r ∈ j.L.anchors) (hne : t ≠ r) :
    Available (room H x y z) t ∨ Available (room H x y z) r := by
  by_contra! hn
  have := j.margin
  have := (j.s.root.light.bad_two j.s.root.prior j.allowed j.sufficient j.low
    (by omega) (by omega) (j.survives ht) (j.survives hr) hne (j.L.marked.mpr ht)
    (j.L.marked.mpr hr) hn.1 hn.2).1
  have := j.budget
  omega

open PA757.Cycles (same_component)
theorem useP (j : Gap H x y z) :
    ∃ t ∈ j.L.P, Available (room H x y z) t := by
  have hu : j.L.u ∈ j.L.P := by simp [Wing.P]
  have hv : j.L.v ∈ j.L.P := by simp [Wing.P]
  rcases j.one_bad (Finset.mem_union_left _ hu) (Finset.mem_union_left _ hv)
    (triple_ne j.s.L j.L.far).2.2 with h|h
  · exact ⟨_,hu,h⟩
  · exact ⟨_,hv,h⟩

theorem useQ (j : Gap H x y z) :
    ∃ t ∈ j.L.Q, Available (room H x y z) t := by
  have hp : j.L.p ∈ j.L.Q := by simp [Wing.Q]
  have hh : j.L.h ∈ j.L.Q := by simp [Wing.Q]
  rcases j.one_bad (Finset.mem_union_right _ hp) (Finset.mem_union_right _ hh)
    (unequal_deg j.L.dp j.L.outside.db) with h|h
  · exact ⟨_,hp,h⟩
  · exact ⟨_,hh,h⟩


theorem compPoint (j : Gap H x y z) {C : sys} (hc : C ∈ comps (room H x y z)) :
    ∃ t ∈ j.L.anchors, t ∈ verts C ∧ Available (room H x y z) t := by
  have h := (j.sufficient.component hc).two_le_marked (nonempty_of_mem_comps hc)
  obtain ⟨i,hi,k,hk,hik⟩ := Finset.one_lt_card.mp h
  obtain ⟨hi,hbi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hk,hbk⟩ := Finset.mem_filter.mp hk
  rw [restrictMarks_apply hi,j.L.marked] at hbi
  rw [restrictMarks_apply hk,j.L.marked] at hbk
  rcases j.one_bad hbi hbk hik with h|h
  · exact ⟨_,hbi,hi,h⟩
  · exact ⟨_,hbk,hk,h⟩

theorem conn (j : Gap H x y z) : Connected (room H x y z) := by
  obtain ⟨i,hi,ai⟩ := j.useP
  obtain ⟨k,hk,ak⟩ := j.useQ
  have hi' := j.survives (Finset.mem_union_left _ hi)
  have h : compOf (room H x y z) i = compOf (room H x y z) k :=
    same_component j.allowed.inA hi' ai ak (j.cross hi hk)
  have hone : comps (room H x y z) = {compOf (room H x y z) i} := by
    ext C
    rw [Finset.mem_singleton]
    constructor
    · intro hc
      obtain ⟨r,hr,hrC,ar⟩ := j.compPoint hc
      have he := vertex_comp_unique hc hrC
      rw [← he]
      rcases Finset.mem_union.mp hr with hp|hq
      · exact (same_component j.allowed.inA (j.survives hr) ar ak (j.cross hp hk)).trans h.symm
      · exact (same_component j.allowed.inA hi' ai ar (j.cross hi hq)).symm
    · rintro rfl
      exact mem_comps.mpr ⟨i,hi',rfl⟩
  apply connected_of_ncomp j.allowed.inA
  rw [ncomp_eq_card_comps,hone,Finset.card_singleton]


theorem bound (j : Gap H x y z) : val (room H x y z) ≤ val H + 216 := by
  have h := j.cost_upper.1
  rw [cost_eq,j.weightEq] at h
  omega

end Gap

#print axioms Gap.conn
end PA757.Review.Psi.Rings

