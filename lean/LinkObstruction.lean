module

public import MarkedComponents
public import LinkDemands

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
If deleting an unavailable low point produces more components than links,
a failed Hall assignment has only one possible shape.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C D W : System α} {x y : α} {b : α → ℕ}
  {P Q O : Finset α}

theorem meeting_count_le (F : System α) (P : Finset α) :
    (meetingPieces F P).card ≤ P.card := by
  have hs : meetingPieces F P ⊆ P.image (compOf F) := by
    intro C hc
    obtain ⟨hc, x, hx⟩ := mem_meetingPieces.mp hc
    obtain ⟨hp, hv⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_image.mpr ⟨x,hp,vertex_comp_unique hc hv⟩
  exact (Finset.card_le_card hs).trans Finset.card_image_le

theorem connected_meeting_links (hc : Connected H) (hf : F ⊂ H) :
    comps F ⊆ (linkDemands H F).biUnion (meetingPieces F) := by
  intro C hC
  have hcl := isClosedIn_of_mem_comps hC
  have hsub := Finset.Subset.trans hcl.1 hf.1
  have hne : (H \ C).Nonempty := Finset.sdiff_nonempty.mpr
    (fun h => hf.2 (Finset.Subset.trans h hcl.1))
  have hd : Disjoint (H \ C) C := Finset.disjoint_left.mpr
    (fun _ h g => (Finset.mem_sdiff.mp h).2 g)
  have hpos := hc.2 _ _ hne (nonempty_of_mem_comps hC) hd (Finset.sdiff_union_of_subset hsub)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨hx,hxc⟩ := Finset.mem_inter.mp hx
  obtain ⟨e,he,hxe⟩ := in_verts_iff.mp hx
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
  have hnf : e ∉ F := fun he' => hn (hcl.2 e he'
    (Finset.not_disjoint_iff.mpr ⟨x,hxe,hxc⟩))
  exact Finset.mem_biUnion.mpr ⟨e ∩ verts F,linkDemands_mem.mpr
    ⟨e,Finset.mem_sdiff.mpr ⟨he,hnf⟩,rfl⟩,mem_meetingPieces.mpr
    ⟨hC, x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxe,verts_mono hcl.1 hxc⟩,hxc⟩⟩⟩

theorem link_count_le (H : System α) (x : α) :
    (linkDemands H (del H {x})).card ≤ deg H x :=
  Finset.card_image_le.trans (single_loss_eq H x).le

theorem single_links_are_pairs (ha : InA H)
    (hx : x ∈ verts H) (hn : (isolates H {x}).card = 0)
    (hp : P ∈ linkDemands H (del H {x})) : P.card = 2 := by
  have hle := linkDemands_of_del_size ha hp
  obtain ⟨e,he,rfl⟩ := linkDemands_mem.mp hp
  have heH := (Finset.mem_sdiff.mp he).1
  have hm := Finset.card_le_card (Finset.sdiff_subset_sdiff
      (edge_subset_verts heH) (Finset.Subset.refl (verts (del H {x}))))
  rw [removed_count (Finset.singleton_subset_iff.mpr hx),Finset.card_singleton] at hm
  have h := Finset.card_sdiff_add_card_inter e (verts (del H {x}))
  have h3 := ha.1.card3 e heH
  omega

theorem component_hall_failure (ha : InA F)
    (hv : ∀ C ∈ comps F, ∀ x ∈ verts C, Available C x)
    (hd : D.card ≤ 2) (hk : D.card < ncomp F)
    (ht : comps F ⊆ D.biUnion (meetingPieces F))
    (hvert : verts (insert O D) ⊆ verts F) (hne : ∀ e ∈ insert O D, e.Nonempty)
    (hbad : ¬ CanMeet F (insert O D)) :
    D.card = 2 ∧ ∃ C ∈ comps F, ∃ P ∈ D, P ⊆ verts C ∧ O ⊆ verts C := by
  have hn : ¬ ∀ W ⊆ insert O D, W.card ≤ (W.biUnion (meetingPieces F)).card :=
    fun hall => hbad (canMeet_of_distinct_pieces ha hv hall)
  push Not at hn
  obtain ⟨W, hw, hfail⟩ := hn
  have hnD : ¬ D ⊆ W := by
    intro hs
    have hle : ncomp F ≤ (W.biUnion (meetingPieces F)).card := by
      rw [ncomp_eq_card_comps]
      apply Finset.card_le_card
      intro C hc
      obtain ⟨e,he,hc'⟩ := Finset.mem_biUnion.mp (ht hc)
      exact Finset.mem_biUnion.mpr ⟨e,hs he,hc'⟩
    have h1 := (Finset.card_le_card hw).trans (Finset.card_insert_le O D)
    omega
  obtain ⟨q, hq⟩ := Finset.sdiff_nonempty.mpr hnD
  obtain ⟨hqD,hqW⟩ := Finset.mem_sdiff.mp hq
  have hh := Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset hw).mpr ⟨q,Finset.mem_insert_of_mem hqD,hqW⟩)
  have hid := Finset.card_insert_le O D
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨B,hB⟩ := meetingPieces_nonempty (hne e (hw he))
    (Finset.Subset.trans (edge_subset_verts (hw he)) hvert)
  have h1 : 0 < (W.biUnion (meetingPieces F)).card :=
    Finset.card_pos.mpr ⟨B,Finset.mem_biUnion.mpr ⟨e,he,hB⟩⟩
  have h2 : W.card = 2 := by omega
  obtain ⟨C,hC⟩ := Finset.card_eq_one.mp
    (show (W.biUnion (meetingPieces F)).card = 1 by omega)
  have hc : C ∈ comps F := meetingFamily_subset F W (by rw [hC]; simp)
  have hall : ∀ e ∈ W, e ⊆ verts C := by
    have hsub := verts_subset_meetingFamily (Finset.Subset.trans (verts_mono hw) hvert)
    rw [hC, Finset.singleton_biUnion] at hsub
    exact fun _ he => Finset.Subset.trans (edge_subset_verts he) hsub
  have hO : O ∈ W := by
    by_contra hnO
    have hwD : W ⊆ D := by
      intro e he
      rcases Finset.mem_insert.mp (hw he) with heq|he'
      · exact (hnO (heq ▸ he)).elim
      exact he'
    have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hwD).mpr ⟨q,hqD,hqW⟩)
    omega
  obtain ⟨P,hP⟩ := Finset.card_pos.mp (show 0 < (W.erase O).card by
    rw [Finset.card_erase_of_mem hO]; omega)
  obtain ⟨hp,hpW⟩ := Finset.mem_erase.mp hP
  exact ⟨by omega,C,hc,P,(Finset.mem_insert.mp (hw hpW)).resolve_left hp,
    hall _ hpW,hall _ hO⟩

end PA757
