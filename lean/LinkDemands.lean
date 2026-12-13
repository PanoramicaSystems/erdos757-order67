module

public import Demands
public import Removal
public import TwoEdge

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
The demands which must be met to extend a cover without additional points.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F : System α} {X e f P Q : Finset α}
    {x y z p q : α} {b : α → ℕ}

def linkDemands (H F : System α) : System α :=
  (H \ F).image (fun e => e ∩ verts F)

theorem linkDemands_mem : P ∈ linkDemands H F ↔ ∃ e ∈ H \ F, e ∩ verts F = P :=
  Finset.mem_image

theorem linkDemands_marks (b : α → ℕ) :
    UsesMarks F (remark H F b) (linkDemands H F) := by
  constructor
  · intro x hx
    obtain ⟨P,hP,hx⟩ := in_verts_iff.mp hx
    obtain ⟨e,_,rfl⟩ := linkDemands_mem.mp hP
    exact (Finset.mem_inter.mp hx).2
  · intro x hx
    rw [remark_apply hx]
    apply le_trans _ (Nat.le_add_left _ _)
    unfold deg linkDemands
    rw [Finset.filter_image]
    apply Finset.card_image_le.trans
    apply Finset.card_le_card
    intro e he
    obtain ⟨he,hxe⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨he,(Finset.mem_inter.mp hxe).1⟩

theorem CanMeet.tau_le (hm : CanMeet F (linkDemands H F)) : tau H ≤ tau F := by
  obtain ⟨T,hT,hmeet⟩ := hm
  rw [← hT.2]
  apply tau_le_card
  intro e he
  by_cases hf : e ∈ F
  · exact hT.1 e hf
  have hd := linkDemands_mem.mpr ⟨e,Finset.mem_sdiff.mpr ⟨he,hf⟩,rfl⟩
  obtain ⟨x,hx⟩ := hmeet _ hd
  obtain ⟨hx,hxt⟩ := Finset.mem_inter.mp hx
  exact ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,hxt⟩⟩

theorem Available.not_meet_links (hv : Available H x) (ha : InA H) (hs : F ⊆ del H {x}) :
    ¬ CanMeet F (linkDemands H F) := by
  intro hm
  have ht := hm.tau_le
  have hu := tau_mono (ha.mono (del_subset H {x})).edges_nonempty hs
  have hw := (available_iff ha).mp hv
  omega

theorem linkDemands_nonadj (ha : InA H) (hs : F ⊆ H)
    (hP : P ∈ linkDemands H F) (hp : p ∈ P) (hq : q ∈ P) :
    ¬ (adjGraph F).Adj p q := by
  obtain ⟨e,he,rfl⟩ := linkDemands_mem.mp hP
  obtain ⟨he,hef⟩ := Finset.mem_sdiff.mp he
  intro hadj
  obtain ⟨hpq,f,hf,hpf,hqf⟩ := adj_iff_incident.mp hadj
  have h := eq_of_two_common ha.1 he (hs hf) hpq
    (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1 hpf hqf
  exact hef (h.symm ▸ hf)

theorem linkDemands_nonempty (ha : InA H) (hd : (verts H \ verts F).card ≤ 2)
    (P : Finset α) (hP : P ∈ linkDemands H F) : P.Nonempty := by
  obtain ⟨e,he,rfl⟩ := linkDemands_mem.mp hP
  have heh := (Finset.mem_sdiff.mp he).1
  have hh : e \ verts F ⊆ verts H \ verts F :=
    Finset.sdiff_subset_sdiff (edge_subset_verts heh) (Finset.Subset.refl _)
  have := (Finset.card_le_card hh).trans hd
  have hc := ha.1.card3 e heh
  have hec := Finset.card_sdiff_add_card_inter e (verts F)
  exact Finset.card_pos.mp (by omega)

/-- On losing at most two vertices, at most one link is a singleton. -/
theorem linkDemands_unique_singleton (ha : InA H) (hd : (verts H \ verts F).card ≤ 2)
    (hP : P ∈ linkDemands H F) (hQ : Q ∈ linkDemands H F)
    (hp : P.card = 1) (hq : Q.card = 1) : P = Q := by
  obtain ⟨e,he,rfl⟩ := linkDemands_mem.mp hP
  obtain ⟨f,hf,rfl⟩ := linkDemands_mem.mp hQ
  have heh := (Finset.mem_sdiff.mp he).1
  have hfh := (Finset.mem_sdiff.mp hf).1
  have hu : ∀ g ∈ H, (g ∩ verts F).card = 1 →
      g \ verts F = verts H \ verts F ∧ (g \ verts F).card = 2 := by
    intro g hg hc
    have hs : g \ verts F ⊆ verts H \ verts F :=
      Finset.sdiff_subset_sdiff (edge_subset_verts hg) (Finset.Subset.refl _)
    have hg3 := ha.1.card3 g hg
    have := Finset.card_sdiff_add_card_inter g (verts F)
    exact ⟨Finset.eq_of_subset_of_card_le hs (by omega),by omega⟩
  obtain ⟨heq,hn⟩ := hu e heh hp
  obtain ⟨hfq,_⟩ := hu f hfh hq
  by_cases h : e = f
  · rw [h]
  have hc := ha.1.linear e heh f hfh h
  have hh : e \ verts F ⊆ e ∩ f := by
    refine Finset.subset_inter Finset.sdiff_subset ?_
    rw [heq, ← hfq]
    exact Finset.sdiff_subset
  have := Finset.card_le_card hh
  omega

theorem linkDemands_of_del_size (ha : InA H) (hP : P ∈ linkDemands H (del H X)) :
    P.card ≤ 2 := by
  obtain ⟨e,he,rfl⟩ := linkDemands_mem.mp hP
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
  have hnd : ¬ Disjoint e X := fun h => hn (Finset.mem_filter.mpr ⟨he,h⟩)
  obtain ⟨x,hxe,hx⟩ := Finset.not_disjoint_iff.mp hnd
  have hne : x ∉ verts (del H X) := fun h =>
    Finset.disjoint_left.mp (disjoint_verts_del H X) h hx
  have hp := Finset.card_pos.mpr (show (e \ verts (del H X)).Nonempty from
    ⟨x,Finset.mem_sdiff.mpr ⟨hxe,hne⟩⟩)
  have he3 := ha.1.card3 e he
  have := Finset.card_sdiff_add_card_inter e (verts (del H X))
  omega

theorem removed_count (hx : X ⊆ verts H) :
    (verts H \ verts (del H X)).card = X.card + (isolates H X).card := by
  rw [Finset.card_sdiff_of_subset (verts_mono (del_subset _ _))]
  have := card_verts_eq_del hx
  omega

theorem del_pair_subset (H : System α) (x y : α) : del H {x,y} ⊆ del H {x} := by
  intro e he
  obtain ⟨h,h'⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨h,h'.mono_right (by simp)⟩

theorem pair_loss_eq (H : System α) (x y : α) :
    (H \ del H {x,y}).card + ((H.filter (x ∈ ·)) ∩ H.filter (y ∈ ·)).card =
      deg H x + deg H y := by
  have he : H \ del H {x,y} = H.filter (x ∈ ·) ∪ H.filter (y ∈ ·) := by
    ext e
    simp only [Finset.mem_sdiff,del,Finset.mem_filter,Finset.mem_union,
      Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
    tauto
  rw [he]
  exact Finset.card_union_add_card_inter _ _

theorem pair_loss_le (ha : InA H) (hne : x ≠ y) :
    deg H x + deg H y ≤ (H \ del H {x,y}).card + 1 := by
  rw [← pair_loss_eq]
  apply Nat.add_le_add_left
  rw [Finset.card_le_one]
  intro e he f hf
  obtain ⟨hex,hey⟩ := Finset.mem_inter.mp he
  obtain ⟨hfx,hfy⟩ := Finset.mem_inter.mp hf
  exact eq_of_two_common ha.1 (Finset.mem_filter.mp hex).1 (Finset.mem_filter.mp hfx).1
    hne (Finset.mem_filter.mp hex).2 (Finset.mem_filter.mp hey).2
      (Finset.mem_filter.mp hfx).2 (Finset.mem_filter.mp hfy).2

theorem pair_loss_nonadj (hn : ¬ (adjGraph H).Adj x y) (hne : x ≠ y) :
    (H \ del H {x,y}).card = deg H x + deg H y := by
  have hh : Disjoint (H.filter (x ∈ ·)) (H.filter (y ∈ ·)) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact hn (adj_iff_incident.mpr ⟨hne,e,(Finset.mem_filter.mp he).1,
      (Finset.mem_filter.mp he).2,(Finset.mem_filter.mp hf).2⟩)
  have h := pair_loss_eq H x y
  rwa [Finset.disjoint_iff_inter_eq_empty.mp hh,Finset.card_empty,Nat.add_zero] at h

end PA757
