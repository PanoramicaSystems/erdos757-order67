module

public import CycleTerminals
public import Expensive

/-! Pan Arabica Systems. The excess on four anchors. No minimum can meet both pairs. -/
@[expose] public section
open E757
namespace PA757.Cycles
variable {α : Type*} [DecidableEq α] {H : System α}
  {x y z w u v a b c d p q r t : α} {e f g : Finset α}

namespace Gap

theorem two (j : Gap H x y z) : ncomp (room H x y z) ≤ 2 := by
  have h := j.sufficient.two_le_weight
  rw [j.weightEq] at h
  omega

theorem tau_le (j : Gap H x y z) :
    tau (del H {z}) ≤ tau (room H x y z) + 2 := by
  have ha := j.s.root.allowed.inA.mono (del_subset H {z})
  have h1 := tau_le_tau_del_add_one ha.edges_nonempty x
  have h2 := tau_le_tau_del_add_one (ha.mono (del_subset _ {x})).edges_nonempty y
  exact h1.trans (Nat.add_le_add_right h2 1)

theorem base (j : Gap H x y z) :
    U (room H x y z) ≤ -61 + 4 * (ncomp (room H x y z) : ℤ) +
      33 * ((tau (del H {z}) : ℤ) - tau (room H x y z)) := by
  have h := j.dropZ.potential
  have h' := j.dropZ.free.ncomp_eq_one (j.s.root.allowed.inA.mono (del_subset H {z}))
  have hm := j.m_eq
  have hn := j.n_le
  unfold U at *
  omega

theorem budget (j : Gap H x y z) : Excess (room H x y z) j.L.marks ≤ 13 := by
  have ht := j.tau_le
  have h := j.base
  have hk := j.two
  rw [Excess_eq, j.weightEq]
  omega

theorem tau_eq (j : Gap H x y z) :
    tau (del H {z}) = tau (room H x y z) + 2 := by
  have hm := j.m_small
  have h0 := j.s.root.earlier.excess_nonneg j.allowed j.sufficient (by omega)
  rw [Excess_eq, j.weightEq] at h0
  have ht := j.tau_le
  have h := j.base
  have hk := j.two
  omega

theorem no_extend (j : Gap H x y z) {T : Finset α}
    (hm : IsTauSet (room H x y z) T) (i : α)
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
  have ht' : t ∈ ({x,j.L.u,j.L.v} : Finset α) := Finset.mem_insert_of_mem ht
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

theorem one_bad [Infinite α] (j : Gap H x y z)
    (hl : Low α H.card (H.card + 1))
    (ht : t ∈ j.L.anchors) (hr : r ∈ j.L.anchors) (hne : t ≠ r) :
    Available (room H x y z) t ∨ Available (room H x y z) r := by
  by_contra! hn
  have hm := j.m_small
  have h := hl.expensive j.s.root.earlier j.allowed j.sufficient (by omega) (by omega)
    (j.survives ht) (j.survives hr) hne (j.L.marked.mpr ht) (j.L.marked.mpr hr)
    (j.degreeUpper ht) (j.degreeUpper hr) hn.1 hn.2
  have h' := j.budget
  omega

end Gap
end PA757.Cycles

