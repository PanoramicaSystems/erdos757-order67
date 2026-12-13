module

public import LowPred

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
The nonleaf, corner and external incompatibility assertions at the current order.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H : System α} {x y z : α}
    {e f : Finset α} {M L : ℕ}

theorem Earlier.support_separated (he : Earlier α M) (ha : Allowed H)
    (hc : CutFree H) (hm : H.card ≤ M) (hu : U H ≤ 4)
    (he' : e ∈ H) (hf : f ∈ H) (hef : e ≠ f) (hx : x ∈ e) (hy : y ∈ f)
    (dx : deg H x = 1) (dy : deg H y = 1) : Disjoint e f := by
  apply Finset.disjoint_left.mpr
  intro z hze hzf
  have dz := two_le_deg he' hf hze hzf hef
  have hzx : x ≠ z := by intro h; rw [h] at dx; omega
  have hzy : y ≠ z := by intro h; rw [h] at dy; omega
  have hxy : x ≠ y := fun h => hef (leaf_only dy hf hy he' (h ▸ hx))
  have hi : 1 < (isolates H {z}).card := Finset.one_lt_card.mpr
    ⟨x,leaf_isolated dx he' hx hze hzx,y,leaf_isolated dy hf hy hzf hzy,hxy⟩
  obtain ⟨h0,h1,h2⟩ := he.one_del ha hc hm (mem_verts_of_mem he' hze)
  omega

theorem Earlier.leaf_partner [Infinite α] (he : Earlier α M) (ha : Allowed H)
    (hc : CutFree H) (hm : H.card + 3 ≤ M) (hu : U H ≤ 2)
    (he' : e ∈ H) (hxe : x ∈ e) (hze : z ∈ e)
    (dx : deg H x = 1) (dz : deg H z = 2)
    (hy : y ∈ verts H) (dy : deg H y ≤ 2) (hi : Incomp H x y) :
    (adjGraph H).Adj x y := by
  have hx := mem_verts_of_mem he' hxe
  have hz := mem_verts_of_mem he' hze
  have hav := he.available_of_U ha hc (by omega) (by omega) hx
  have hxy := hav.ne_of_incomp hi
  have hxz : x ≠ z := by intro h; rw [h] at dx; omega
  by_contra hn
  have hyne : y ∉ e := fun h => hn (adj_iff_incident.mpr ⟨hxy,e,he',hxe,h⟩)
  have hzy : z ≠ y := fun h => hyne (h ▸ hze)
  have hadj : (adjGraph H).Adj z y := by
    by_contra hn'
    exact he.noFork ha hc hu (by omega)
      ⟨hx,hz,hy,by omega,by omega,dy,hxz,hxy,hzy,hn',leaf_incomp dx he' hxe hze hxz,hi⟩
  obtain ⟨_,f,hf,hzf,hyf⟩ := adj_iff_incident.mp hadj
  have hef : e ≠ f := fun h => hyne (h.symm ▸ hyf)
  have dy' : deg H y ≠ 1 := fun h => Finset.disjoint_left.mp
    (he.support_separated ha hc (by omega) (by omega) he' hf hef hxe hyf dx h) hze hzf
  have hp := one_le_deg hy
  have hI := two_edges_isolated dz.le he' hf hze hzf hef hxe hyf hxz.symm hzy
  have hpos := Finset.card_pos.mpr (show (isolates H {x,y}).Nonempty from ⟨z,hI⟩)
  have hD := pair_loss_nonadj hn hxy
  obtain ⟨h0,h1,h2⟩ := he.pair_del ha hc (by omega) hx hy hxy hi
  omega

theorem Low.degreeSum_pair (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hc : CutFree H) (hm : H.card ≤ M) (hn : H.card ≤ L)
    (hu : U H ≤ 1) (hx : x ∈ verts H) (hy : y ∈ verts H)
    (hd : 4 ≤ deg H x + deg H y) : ¬ Incomp H x y := by
  intro hi
  have hav := he.available_of_U ha hc hm (by omega) hx
  have hxy := hav.ne_of_incomp hi
  obtain ⟨h0,h1,h2⟩ := he.pair_del ha hc hm hx hy hxy hi
  have hgap := pair_loss_le ha.inA hxy
  have hX : ({x,y} : Finset α) ⊆ verts H :=
    Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩
  apply hl.links_obstruction he ha hc hm hn hav (del_pair_subset H x y)
  · omega
  · rw [removed_count hX,Finset.card_pair hxy]
    omega
  · by_cases hD : (H \ del H {x,y}).card = 3 <;> omega

theorem Low.corner_two (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hc : CutFree H) (hm : H.card ≤ M) (hn : H.card ≤ L)
    (hu : U H ≤ 1) (he' : e ∈ H) (hx : x ∈ e) (hy : y ∈ e)
    (hne : x ≠ y) (dx : deg H x = 1) : deg H y = 2 := by
  have hyH := mem_verts_of_mem he' hy
  have hlow := hc.nonleaf_corner ha.inA (by omega) he' hx hy hne dx
  have hup := ha.subcubic y
  by_contra h
  have dy : deg H y = 3 := by omega
  have hav := he.available_of_U ha hc hm (by omega) hyH
  have hpos := Finset.card_pos.mpr (show (isolates H {y}).Nonempty from
    ⟨x,leaf_isolated dx he' hx hy hne⟩)
  obtain ⟨h0,h1,h2⟩ := he.one_del ha hc hm hyH
  apply hl.links_obstruction he ha hc hm hn hav (Finset.Subset.refl _)
  · rw [single_loss_eq,dy]
  · rw [removed_count (Finset.singleton_subset_iff.mpr hyH),Finset.card_singleton]
    omega
  · omega

theorem Low.partner_of_leaf [Infinite α] (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hc : CutFree H) (hm : H.card + 3 ≤ M) (hn : H.card ≤ L)
    (hu : U H ≤ 1) (hx : x ∈ verts H) (hy : y ∈ verts H)
    (dx : deg H x = 1) (dy : deg H y ≤ 2) (hi : Incomp H x y) :
    (adjGraph H).Adj x y := by
  obtain ⟨e,he',hxe⟩ := in_verts_iff.mp hx
  have hpos := Finset.card_erase_add_one hxe
  rw [ha.inA.1.card3 e he'] at hpos
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (e.erase x).card by omega)
  obtain ⟨hzx,hze⟩ := Finset.mem_erase.mp hz
  have dz := hl.corner_two he ha hc (by omega) hn hu he' hxe hze hzx.symm dx
  exact he.leaf_partner ha hc hm (by omega) he' hxe hze dx dz hy dy hi

theorem Low.partial [Infinite α] (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hc : CutFree H) (hm : H.card ≤ M) (hn : H.card ≤ L) :
    LowPartial H M where
  nonleafPair hu x y dx dy := hl.degreeSum_pair he ha hc hm hn hu
    (mem_verts_of_deg_pos (by omega)) (mem_verts_of_deg_pos (by omega)) (by omega)
  corner hu _ he' _ _ hx hy hne dx := hl.corner_two he ha hc hm hn hu he' hx hy hne dx
  separated hu _ _ he' hf hef _ _ hx hy dx dy :=
    he.support_separated ha hc hm (by omega) he' hf hef hx hy dx dy
  outside hu hm' x y hx hy hi := by
    have dx := one_le_deg hx
    have dy := one_le_deg hy
    have hd : ¬ 4 ≤ deg H x + deg H y :=
      fun h => hl.degreeSum_pair he ha hc hm hn hu hx hy h hi
    have hleaf : deg H x = 1 ∨ deg H y = 1 := by omega
    have hadj : (adjGraph H).Adj x y := by
      rcases hleaf with h|h
      · exact hl.partner_of_leaf he ha hc hm' hn hu hx hy h (by omega) hi
      · exact (hl.partner_of_leaf he ha hc hm' hn hu hy hx h (by omega) hi.symm).symm
    obtain ⟨hne,e,he',hxe,hye⟩ := adj_iff_incident.mp hadj
    exact ⟨hne,e,he',hxe,hye,hleaf⟩

end PA757
