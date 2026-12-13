module

public import RestoreLinks

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
A connected cubic deletion of a minimum counterexample has no cut.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] [Infinite α]
  {H K D F : System α} {b : α → ℕ} {x : α}

namespace CubicPorts

omit [Infinite α] in
theorem seven (h : CubicPorts H K D b x) (hc : Connected K) : Excess K b ≤ 7 := by
  have := h.excess
  rw [hc.ncomp_eq_one h.allowed.inA] at this
  omega

theorem tools (h : CubicPorts H K D b x) (st : JoinState K F D b)
    (hl : ∀ C ∈ comps F, LowOne C H.card) : JoinTools K F D := by
  have sub : ∀ C ∈ comps F, C ⊆ K := fun _ hc =>
    Finset.Subset.trans (isClosedIn_of_mem_comps hc).1 st.split.sub
  constructor
  · intro C hc e he f hf _ hec hfc
    exact h.restore (sub C hc) (st.split.free C hc)
      ((st.caps.excess_ge hc).trans ((st.caps.excess_le hc).trans
        (st.split.excess_le.trans (h.seven st.conn)))) he hf hec hfc
  · intro C hc hu e he hec j hj hjc
    obtain ⟨z,hz⟩ := hjc
    obtain ⟨hzj,hzc⟩ := Finset.mem_inter.mp hz
    apply h.single (sub C hc) (st.split.free C hc) hu he hec hzj hzc
    have hzF := deg_mono (isClosedIn_of_mem_comps hc).1 z
    have hzK := deg_split st.split.sub z
    have hzj' := one_le_deg (mem_verts_of_mem hj hzj)
    have hzu := h.allowed.subcubic z
    omega
  · intro C hc hu j _ hjc e _ f _ hec hfc
    obtain ⟨z,hz⟩ := hjc
    obtain ⟨p,hp⟩ := hec
    obtain ⟨q,hq⟩ := hfc
    obtain ⟨hzj,hzc⟩ := Finset.mem_inter.mp hz
    obtain ⟨hpe,hpc⟩ := Finset.mem_inter.mp hp
    obtain ⟨hqf,hqc⟩ := Finset.mem_inter.mp hq
    by_cases hip : Incomp C z p
    · by_cases hiq : Incomp C z q
      · have hcM : C.card + 3 ≤ H.card := by
          have := Finset.card_le_card (sub C hc)
          have := h.card
          omega
        exact Or.inr (Or.inr (canMeet_of_compatible
          ((hl C hc).noTriangle hu hcM hzc hpc hqc hip hiq) hpe hqf))
      · exact Or.inr (Or.inl (canMeet_of_compatible hiq hzj hqf))
    · exact Or.inl (canMeet_of_compatible hip hzj hpe)

theorem free_of_connected (h : CubicPorts H K D b x) (hc : Connected K) : CutFree K := by
  by_contra hn
  have hx := h.seven hc
  obtain ⟨F,hs,pc,hl⟩ := Low.capacity h.low h.minH.earlier h.allowed h.sufficient h.order
    (Nat.lt_succ_of_lt h.order) (by omega)
  have st : JoinState K F D b :=
    ⟨h.allowed.inA,hc,hn,hs,pc,h.potential hc,h.marks,h.weight_eq,h.full,h.count,h.pairs⟩
  exact h.failure (st.meet (h.tools st hl))

end CubicPorts
end PA757
