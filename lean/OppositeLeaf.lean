module

public import CycleAPI
public import LowCorners

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Section 7. Separation of leaf supports after deletion of a cubic point.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H : System α} {x : α}

theorem CubicDrop.ne_singleton (h : CubicDrop H x) (ha : InA H)
    (hx : deg H x = 3) (e : Finset α) : del H {x} ≠ {e} := by
  intro he
  obtain ⟨f,hf,hxf⟩ := in_verts_iff.mp (mem_verts_of_deg_pos (by omega : 0 < deg H x))
  have he' : e ∈ del H {x} := by rw [he]; simp
  have hxe : x ∉ e := fun m => Finset.disjoint_left.mp (Finset.mem_filter.mp he').2 m
    (Finset.mem_singleton_self _)
  have hfe : f ≠ e := fun h => hxe (h ▸ hxf)
  have hone := ha.1.linear f hf e (del_subset _ _ he') hfe
  have hv := h.verts_eq
  rw [he,verts_singleton] at hv
  have hs : f.erase x ⊆ f ∩ e := by
    apply Finset.subset_inter (Finset.erase_subset _ _)
    rw [hv]
    exact Finset.erase_subset_erase x (edge_subset_verts hf)
  have hcard := Finset.card_erase_add_one hxf
  rw [ha.1.card3 _ hf] at hcard
  have := Finset.card_le_card hs
  omega

theorem Minimum.separateLeaves (h : Minimum H) (hcd : CubicDeletion H) : SeparateLeaves H := by
  intro x hx e f he hf a b ha hb hab da db
  have hd := hcd x hx
  have hk := h.allowed.mono (del_subset H {x})
  have hef : e ≠ f := by
    intro hef
    subst f
    exact hd.ne_singleton h.allowed.inA hx e
      (hd.free.double_leaf hk.inA he ha hb hab da db)
  exact h.earlier.support_separated hk hd.free (Finset.card_le_card (del_subset _ _))
    (by have := hd.potential; omega) he hf hef ha hb da db

end PA757
