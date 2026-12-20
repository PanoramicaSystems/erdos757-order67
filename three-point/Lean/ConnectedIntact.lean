import Leaf
/- Adapted from Leaf.lean. Connectedness is an explicit input here. -/
namespace Descent.Forward
open Liu757 OpenProblemsLab.HY LeafProof
variable {E F : Family ℕ} {V : Finset ℕ}
variable (bound : ∀ {E : Family ℕ}, InQ E → 9 * τ E ≤ 3 * (verts E).card + E.card)
  (prop4 : PropFour ℕ)

include bound prop4

private lemma no_tight_subleaf {x : ℕ} (hx : deg E x = 1) (hxV : x ∈ V)
    (hF : F ⊆ E) (hq : InQ F) (hv : verts F ⊆ V)
    (ht : 3 * V.card + F.card ≤ 9 * τ F) : False := by
  have hb := bound hq
  have hc := Finset.card_le_card hv
  have he := Finset.eq_of_subset_of_card_le hv (by omega)
  have hxF : x ∈ verts F := he.symm ▸ hxV
  obtain ⟨e,he,hxe⟩ := mem_verts.mp hxF
  have hpos : 0 < deg F x := Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hxe⟩⟩
  have hle : deg F x ≤ deg E x := by
    unfold deg
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ hF
  exact tight_no_leaf bound prop4 hq (by omega) x (by omega)

/-- In a system of gap at least three, a leaf and slack at most one force an
embedded block with no additional edge incident to its interior. -/
theorem connected_intact (hq : InQ E) (hv : verts E ⊆ V)
    (hj : Joined E) (hgap : E.card + 3 ≤ V.card) (hleaf : ∃ x, deg E x = 1)
    (hs : 3 * V.card + E.card ≤ 9 * τ E + 1) :
    ∃ (t : Fin 3) (g : Fin 9 → ℕ), Function.Injective g ∧
      Block.edges g t ⊆ E ∧ Inc E (Block.inside g) = Block.edges g t := by
  obtain ⟨x,hx⟩ := hleaf
  obtain ⟨e,he,hxe,_⟩ := unique_edge hx
  have hxV := hv (subset_verts he hxe)
  have hvc := Finset.card_le_card hv
  have hc : Critical E := by
    intro f hf
    by_contra hlt
    have hsub := Finset.erase_subset f E
    have hm := Finset.card_erase_add_one hf
    exact no_tight_subleaf bound prop4 hx hxV hsub (hq.mono hsub)
      ((verts_mono hsub).trans hv) (by omega)
  have hp : Piece E := ⟨⟨e,he⟩,hq.clean,hc,hj⟩
  have hl : 0 < L E E := by
    rcases (prop4 E E hq.admiss hp).bound with h|h
    · unfold excess pot potOn at h
      rw [hq.bill] at h
      omega
    · exact False.elim (pair_no_leaf hq h.2.2 x hx)
  obtain ⟨I,hfit,hcred⟩ := live_iff.mp hl
  have hsmall := hfit.small hcred
  obtain ⟨t,g,hg,hb,rfl⟩ := hfit
  have hb' : Block.edges g t ⊆ E := hb.trans Finset.inter_subset_left
  have hr := Block.removable hg hb'
  refine ⟨t,g,hg,hb', (Finset.eq_of_subset_of_card_le hr.contact ?_).symm⟩
  by_contra hlarge
  have h6 := hr.six
  have h7 := hr.seven
  have hd := drop_three hq.clean hr hsmall
  have hrem := Finset.card_sdiff_add_card_eq_card (hr.used.trans hv)
  have hm := inc_card_add_del E (Block.inside g)
  have hx' := Finset.mem_sdiff.mpr ⟨hxV,outside hg hb' hx⟩
  have hsub := del_subset E (Block.inside g)
  exact no_tight_subleaf bound prop4 hx hx' hsub (hq.mono hsub) (ground_del hv _) (by omega)

end Descent.Forward
