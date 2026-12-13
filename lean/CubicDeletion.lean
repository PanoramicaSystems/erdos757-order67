module

public import CubicCut
public import CubicThree

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Deleting any point of degree three in the least counterexample.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H K D : System α} {b : α → ℕ} {x : α}

theorem CubicPorts.connected [Infinite α] (h : CubicPorts H K D b x)
    (tri : TripleBound α H.card) : Connected K := by
  have hlo := one_le_ncomp h.allowed.inA.edges_nonempty h.nonempty
  have hhi := h.count_le_two
  by_cases ho : ncomp K = 1
  · exact connected_of_ncomp h.allowed.inA ho
  have htwo : ncomp K = 2 := by omega
  rw [ncomp_eq_card_comps] at htwo
  obtain ⟨A,B,hab,hc⟩ := Finset.card_eq_two.mp htwo
  have hd : CubicDual H K D A B b x := ⟨h,hc,hab⟩
  exact (hd.impossible tri).elim

theorem Minimum.cubicDeletion [Infinite α] (hm : Minimum H)
    (hl : Low α H.card (H.card + 1)) (tri : TripleBound α H.card) : CubicDeletion H := by
  intro x hx
  have h := hm.ports hl hx
  have hc := h.connected tri
  exact ⟨h.free_of_connected hc,h.potential hc,h.covers,h.verts_eq,h.card,h.available⟩

theorem CubicDrop.potential_eq (hd : CubicDrop H x) (hm : Minimum H) :
    U (del H {x}) = U H + 4 := by
  have ha := hm.allowed.inA
  have hx : x ∈ verts H := by
    by_contra hn
    have hdeg : ¬ 0 < deg H x := fun h => hn (mem_verts_of_deg_pos h)
    have hc := card_eq_card_del_add_deg H x
    have := hd.card_eq
    omega
  have hc := hd.card_eq
  rw [U,U,hd.verts_eq,Finset.card_erase_of_mem hx,
    hd.free.ncomp_eq_one (ha.mono (del_subset _ _)),hm.free.ncomp_eq_one ha,hd.tau_eq]
  have hp := Finset.card_pos.mpr (show (verts H).Nonempty from ⟨x,hx⟩)
  omega

end PA757
