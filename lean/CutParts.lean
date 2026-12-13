module

public import Removal

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Binary partitions at a shared vertex or between disconnected pieces.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F A B C D : System α} {x p : α} {b : α → ℕ}

theorem subset_disjoint_of_disjoint {A B C D : System α}
    (h1 : A ⊆ C) (h2 : B ⊆ D) (hd : Disjoint (verts C) (verts D)) :
    Disjoint (verts A) (verts B) :=
  hd.mono (verts_mono h1) (verts_mono h2)

theorem Connected.across (hc : Connected C) (hs : C ⊆ A ∪ B)
    (hd : Disjoint A B) (hv : Disjoint (verts A) (verts B)) :
    C ⊆ A ∨ C ⊆ B := by
  by_contra! hn
  obtain ⟨ha, hb⟩ := hn
  have han : (C ∩ A).Nonempty := by
    obtain ⟨e, he⟩ := Finset.sdiff_nonempty.mpr hb
    obtain ⟨he, hx⟩ := Finset.mem_sdiff.mp he
    exact ⟨e, Finset.mem_inter.mpr ⟨he, (Finset.mem_union.mp (hs he)).resolve_right hx⟩⟩
  have hbn : (C ∩ B).Nonempty := by
    obtain ⟨e, he⟩ := Finset.sdiff_nonempty.mpr ha
    obtain ⟨he, hx⟩ := Finset.mem_sdiff.mp he
    exact ⟨e, Finset.mem_inter.mpr ⟨he, (Finset.mem_union.mp (hs he)).resolve_left hx⟩⟩
  have hu : (C ∩ A) ∪ (C ∩ B) = C := by
    ext e
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h,-⟩|⟨h,-⟩) <;> exact h
    · intro he
      rcases Finset.mem_union.mp (hs he) with h | h
      · exact Or.inl ⟨he,h⟩
      · exact Or.inr ⟨he,h⟩
  have h := hc.2 _ _ han hbn (hd.mono Finset.inter_subset_right Finset.inter_subset_right) hu
  have hd' : Disjoint (verts (C ∩ A)) (verts (C ∩ B)) :=
    subset_disjoint_of_disjoint Finset.inter_subset_right Finset.inter_subset_right hv
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd', Finset.card_empty] at h
  omega

theorem Connected.sub_of_closed (hc : Connected C) (ha : InA H)
    (hs : C ⊆ H) (hd : IsClosedIn H D) (hx : x ∈ verts C) (hy : x ∈ verts D) :
    C ⊆ D := by
  obtain ⟨e, he, hxe⟩ := in_verts_iff.mp hx
  have heD := hd.2 e (hs he) (Finset.not_disjoint_iff.mpr ⟨x, hxe, hy⟩)
  have hn : (C ∩ D).Nonempty := ⟨e, Finset.mem_inter.mpr ⟨he, heD⟩⟩
  have heq : C ∩ D = C := by
    apply eq_of_closed Finset.inter_subset_left hn (ha.mono hs).edges_nonempty
      (hc.ncomp_eq_one (ha.mono hs))
    intro e he h
    obtain ⟨y, hye, hy'⟩ := Finset.not_disjoint_iff.mp h
    exact Finset.mem_inter.mpr ⟨he, hd.2 _ (hs he) (Finset.not_disjoint_iff.mpr
      ⟨y, hye, verts_mono Finset.inter_subset_right hy'⟩)⟩
  exact fun _ h => (Finset.mem_inter.mp (show _ ∈ C ∩ D by rw [heq]; exact h)).2

theorem mem_comps_of_connected_closed (ha : InA H) (hc : Connected C) (hcl : IsClosedIn H C) :
    C ∈ comps H := by
  obtain ⟨e, he⟩ := hc.1
  obtain ⟨p, hp⟩ := ha.edges_nonempty e (hcl.1 he)
  have hpc := mem_verts_of_mem he hp
  have hph := verts_mono hcl.1 hpc
  have hpk := mem_verts_compOf hph
  have hk : compOf H p ∈ comps H := mem_comps.mpr ⟨p,hph,rfl⟩
  have hd := isClosedIn_compOf H p
  exact mem_comps.mpr ⟨p,hph, Finset.Subset.antisymm
    ((connected_component ha hk).sub_of_closed ha hd.1 hcl hpk hpc)
    (hc.sub_of_closed ha hcl.1 hd hpc hpk)⟩

theorem mem_comps_intermediate (ha : InA H) (hc : C ∈ comps H)
    (hs : C ⊆ F) (hf : F ⊆ H) : C ∈ comps F := by
  apply mem_comps_of_connected_closed (ha.mono hf) (connected_component ha hc)
  exact ⟨hs, fun e he => (isClosedIn_of_mem_comps hc).2 e (hf he)⟩

theorem comps_eq_singleton (hc : Connected H) (ha : InA H) :
    comps H = {H} := by
  have he : H ∈ comps H := mem_comps_of_connected_closed ha hc
    ⟨Finset.Subset.refl _, fun _ he _ => he⟩
  have hc1 := hc.ncomp_eq_one ha
  rw [ncomp_eq_card_comps] at hc1
  obtain ⟨e, h⟩ := Finset.card_eq_one.mp hc1
  rw [h] at he ⊢
  rw [Finset.mem_singleton.mp he]

theorem comps_union_cases (ha : InA (A ∪ B)) (hd : Disjoint A B)
    (hv : Disjoint (verts A) (verts B)) (hc : C ∈ comps (A ∪ B)) :
    C ∈ comps A ∨ C ∈ comps B := by
  rcases (connected_component ha hc).across (isClosedIn_of_mem_comps hc).1 hd hv with h|h
  · exact Or.inl (mem_comps_intermediate ha hc h Finset.subset_union_left)
  · exact Or.inr (mem_comps_intermediate ha hc h Finset.subset_union_right)

theorem Connected.left_of_cut (h : Connected (A ∪ B)) (hna : A.Nonempty)
    (hd : Disjoint A B) (hi : verts A ∩ verts B = {p}) : Connected A := by
  refine ⟨hna, ?_⟩
  intro C D hnc hnd hcd hu
  subst A
  have hh : ∀ X Y : System α, X.Nonempty → Y.Nonempty →
      Disjoint X Y → X ∪ Y = C ∪ D → p ∉ verts X →
      1 ≤ (verts X ∩ verts Y).card := by
    intro X Y hnx hny hxy he hp
    have hxB : Disjoint X B := by
      apply hd.mono_left
      rw [← he]
      exact Finset.subset_union_left
    have hu' : X ∪ (Y ∪ B) = C ∪ D ∪ B := by rw [← Finset.union_assoc, he]
    have h₁ := h.2 X (Y ∪ B) hnx (hny.mono Finset.subset_union_left)
      (Finset.disjoint_union_right.mpr ⟨hxy, hxB⟩) hu'
    obtain ⟨x, hx⟩ := Finset.card_pos.mp h₁
    obtain ⟨hxX, hxY⟩ := Finset.mem_inter.mp hx
    rw [verts_union] at hxY
    rcases Finset.mem_union.mp hxY with hy | hy
    · exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxX,hy⟩⟩
    · have hx : x ∈ verts (C ∪ D) ∩ verts B := by
        rw [← he, verts_union]
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hxX),hy⟩
      rw [hi, Finset.mem_singleton] at hx
      exact (hp (hx ▸ hxX)).elim
  by_cases hp : p ∈ verts C
  · by_cases hp' : p ∈ verts D
    · exact Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨hp,hp'⟩⟩
    rw [Finset.inter_comm]
    exact hh D C hnd hnc hcd.symm (Finset.union_comm _ _) hp'
  exact hh C D hnc hnd hcd rfl hp

end PA757
