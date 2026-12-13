module

public import CycleBudget

/-! Pan Arabica Systems. Incompatible available points must live in one component. -/
@[expose] public section
open E757
namespace PA757.Cycles
variable {α : Type*} [DecidableEq α] {H : System α}
  {x y z w u v a b c d p q r t : α} {e f g : Finset α}

theorem closed_restrict {A : System α} {T : Finset α}
    (ha : InA H) (hc : IsClosedIn H A) (ht : IsTauSet H T) :
    IsTauSet A (T ∩ verts A) ∧ IsTauSet (H \ A) (T \ verts A) := by
  have h1 : IsTransversal A (T ∩ verts A) := by
    intro e he
    obtain ⟨i,hi⟩ := ht.1 e (hc.1 he)
    obtain ⟨he',ht'⟩ := Finset.mem_inter.mp hi
    exact ⟨i,Finset.mem_inter.mpr ⟨he',Finset.mem_inter.mpr ⟨ht',mem_verts_of_mem he he'⟩⟩⟩
  have h2 : IsTransversal (H \ A) (T \ verts A) := by
    intro e he
    obtain ⟨i,hi⟩ := ht.1 e (Finset.mem_sdiff.mp he).1
    obtain ⟨he',ht'⟩ := Finset.mem_inter.mp hi
    have hn := Finset.disjoint_right.mp (closed_complement_disjoint hc)
      (mem_verts_of_mem he he')
    exact ⟨i,Finset.mem_inter.mpr ⟨he',Finset.mem_sdiff.mpr ⟨ht',hn⟩⟩⟩
  have h3 := tau_le_card h1
  have h4 := tau_le_card h2
  have h5 := closed_tau_split ha hc
  have h6 := Finset.card_sdiff_add_card_inter T (verts A)
  have ht' := ht.2
  exact ⟨⟨h1,by omega⟩,⟨h2,by omega⟩⟩

theorem same_component (ha : InA H) (hx : x ∈ verts H)
    (ax : Available H x) (ay : Available H y) (hi : Incomp H x y) :
    compOf H x = compOf H y := by
  have hc : compOf H x ∈ comps H := mem_comps.mpr ⟨x,hx,rfl⟩
  have hcl := isClosedIn_of_mem_comps hc
  by_contra hn
  have hy' : y ∉ verts (compOf H x) :=
    fun h => hn (vertex_comp_unique hc h).symm
  obtain ⟨T,hT,ht⟩ := ax
  obtain ⟨S,hS,hs⟩ := ay
  exact hi _ (closed_tau_combine ha hcl (closed_restrict ha hcl hT).1
    (closed_restrict ha hcl hS).2)
    ⟨Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ht,mem_verts_compOf hx⟩),
      Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hs,hy'⟩)⟩

namespace Gap
variable [Infinite α] (j : Gap H x y z) (hl : Low α H.card (H.card + 1))
include hl

theorem useP (j : Gap H x y z) :
    ∃ t ∈ j.L.P, Available (room H x y z) t := by
  have hu : j.L.u ∈ j.L.P := by simp [Wing.P]
  have hv : j.L.v ∈ j.L.P := by simp [Wing.P]
  rcases j.one_bad hl (Finset.mem_union_left _ hu) (Finset.mem_union_left _ hv)
    (triple_ne j.s.L j.L.far).2.2 with h|h
  · exact ⟨_,hu,h⟩
  · exact ⟨_,hv,h⟩

theorem useQ (j : Gap H x y z) :
    ∃ t ∈ j.L.Q, Available (room H x y z) t := by
  have hp : j.L.p ∈ j.L.Q := by simp [Wing.Q]
  have hh : j.L.h ∈ j.L.Q := by simp [Wing.Q]
  rcases j.one_bad hl (Finset.mem_union_right _ hp) (Finset.mem_union_right _ hh)
    (unequal_deg j.L.dp j.L.outside.db) with h|h
  · exact ⟨_,hp,h⟩
  · exact ⟨_,hh,h⟩


theorem compPoint (j : Gap H x y z) {C : System α} (hc : C ∈ comps (room H x y z)) :
    ∃ t ∈ j.L.anchors, t ∈ verts C ∧ Available (room H x y z) t := by
  have h := (j.sufficient.component hc).two_le_marked (nonempty_of_mem_comps hc)
  obtain ⟨i,hi,k,hk,hik⟩ := Finset.one_lt_card.mp h
  obtain ⟨hi,hbi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hk,hbk⟩ := Finset.mem_filter.mp hk
  rw [restrictMarks_apply hi,j.L.marked] at hbi
  rw [restrictMarks_apply hk,j.L.marked] at hbk
  rcases j.one_bad hl hbi hbk hik with h|h
  · exact ⟨_,hbi,hi,h⟩
  · exact ⟨_,hbk,hk,h⟩

theorem conn (j : Gap H x y z) : Connected (room H x y z) := by
  obtain ⟨i,hi,ai⟩ := j.useP hl
  obtain ⟨k,hk,ak⟩ := j.useQ hl
  have hi' := j.survives (Finset.mem_union_left _ hi)
  have h : compOf (room H x y z) i = compOf (room H x y z) k :=
    same_component j.allowed.inA hi' ai ak (j.cross hi hk)
  have hone : comps (room H x y z) = {compOf (room H x y z) i} := by
    ext C
    rw [Finset.mem_singleton]
    constructor
    · intro hc
      obtain ⟨r,hr,hrC,ar⟩ := j.compPoint hl hc
      have he := vertex_comp_unique hc hrC
      rw [← he]
      rcases Finset.mem_union.mp hr with hp|hq
      · exact (same_component j.allowed.inA (j.survives hr) ar ak (j.cross hp hk)).trans h.symm
      · exact (same_component j.allowed.inA hi' ai ar (j.cross hi hq)).symm
    · rintro rfl
      exact mem_comps.mpr ⟨i,hi',rfl⟩
  apply connected_of_ncomp j.allowed.inA
  rw [ncomp_eq_card_comps,hone,Finset.card_singleton]

theorem bound (j : Gap H x y z) : U (room H x y z) ≤ 9 := by
  have ht := j.tau_le
  have hk := (j.conn hl).ncomp_eq_one j.allowed.inA
  have h := j.base
  omega

theorem allGood (j : Gap H x y z) (ht : t ∈ j.L.anchors) :
    Available (room H x y z) t := by
  have hm := j.m_small
  have hk := (j.conn hl).ncomp_eq_one j.allowed.inA
  have hu := j.bound hl
  exact j.s.root.earlier.available_anchor j.allowed (j.conn hl) j.sufficient (by omega)
    (by rw [Excess_eq,j.weightEq,hk]; omega) (j.survives ht) (j.L.marked.mpr ht)

end Gap
end PA757.Cycles

