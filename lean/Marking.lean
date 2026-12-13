module

public import AnchorAPI

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Sufficient anchor lists are inherited under deletion of edges. The weight
estimates hold without the U inequality.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F A B C : System α} {x : α} {b d : α → ℕ}

theorem in_verts_iff : x ∈ verts H ↔ ∃ e ∈ H, x ∈ e := by
  simp [verts]

theorem edge_subset_verts {e : Finset α} (he : e ∈ H) : e ⊆ verts H :=
  fun _ hx => mem_verts_of_mem he hx

theorem deg_zero_of_not_mem (hx : x ∉ verts H) : deg H x = 0 :=
  Nat.eq_zero_of_not_pos (fun h => hx (deg_mem_iff.mp h))

theorem restrictMarks_zero (H : System α) (b : α → ℕ) (hx : x ∉ verts H) :
    restrictMarks H b x = 0 := by simp [restrictMarks, hx]

theorem weight_restrict (H : System α) (b : α → ℕ) : weight H (restrictMarks H b) = weight H b :=
  Finset.sum_congr rfl fun _ hx => restrictMarks_apply hx

theorem excess_restrict (H : System α) (b : α → ℕ) :
    Excess H (restrictMarks H b) = Excess H b := by
  rw [Excess_eq, weight_restrict, Excess_eq]

theorem weight_remark (H F : System α) (b : α → ℕ) :
    weight F (remark H F b) = weight F b + weight F (deg (H \ F)) := by
  unfold remark
  rw [weight_restrict]
  exact Finset.sum_add_distrib

theorem weight_congr (hb : ∀ x ∈ verts H, b x = d x) : weight H b = weight H d :=
  Finset.sum_congr rfl hb

theorem weight_union (hd : Disjoint (verts A) (verts B)) (b : α → ℕ) :
    weight (A ∪ B) b = weight A b + weight B b := by
  unfold weight
  rw [verts_union, Finset.sum_union hd]

theorem weight_mono (hb : ∀ x ∈ verts H, b x ≤ d x) : weight H b ≤ weight H d :=
  Finset.sum_le_sum hb

theorem remark_compose (hA : A ⊆ F) (hf : F ⊆ H) (b : α → ℕ) :
    remark F A (remark H F b) = remark H A b := by
  funext x
  by_cases hx : x ∈ verts A
  · rw [remark_apply hx, remark_apply hx, remark_apply (verts_mono hA hx)]
    have he := deg_split hA x
    have hg := deg_split hf x
    have hh := deg_split (Finset.Subset.trans hA hf) x
    omega
  · simp [remark, restrictMarks, hx]

theorem remark_self (hb : Sufficient H b) : remark H H b = b := by
  funext x
  by_cases hx : x ∈ verts H
  · simp [remark, restrictMarks, hx, deg]
  · simp [remark, restrictMarks, hx, hb.1 x hx]

/-- Every old contact of A within H is either inherited or explicitly marked
when passing to an intermediate family F. -/
theorem remark_contacts (ha : A ⊆ F) :
    ((verts A).filter fun x => 0 < b x ∨ x ∈ verts (H \ A)) ⊆
      ((verts A).filter fun x => 0 < remark H F b x ∨ x ∈ verts (F \ A)) := by
  intro x hx
  obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hx, ?_⟩
  rw [remark_apply (verts_mono ha hx)]
  rcases hp with hb | hh
  · exact Or.inl (by omega)
  obtain ⟨e, he, hxe⟩ := in_verts_iff.mp hh
  obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
  by_cases heF : e ∈ F
  · exact Or.inr (mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨heF, hn⟩) hxe)
  · have h : 0 < deg (H \ F) x :=
      one_le_deg (mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨he, heF⟩) hxe)
    exact Or.inl (by omega)

theorem Sufficient.remark (hb : Sufficient H b) (hs : F ⊆ H) :
    Sufficient F (PA757.remark H F b) := by
  refine ⟨fun x hx => restrictMarks_zero _ _ hx, ?_⟩
  intro A ha hne
  exact (hb.2 A (Finset.Subset.trans ha hs) hne).trans
    (Finset.card_le_card (remark_contacts ha))

theorem CutFree.remark (hc : CutFree H) (hs : F ⊂ H) :
    Sufficient F (PA757.remark H F 0) := by
  refine ⟨fun _ hx => restrictMarks_zero _ _ hx, ?_⟩
  intro A ha hne
  have h' := Finset.Subset.trans ha hs.1
  have hd : Disjoint (H \ A) A :=
    Finset.disjoint_left.mpr fun _ he hx => (Finset.mem_sdiff.mp he).2 hx
  have hn : (H \ A).Nonempty := Finset.sdiff_nonempty.mpr
    (fun hh => hs.2 (Finset.Subset.trans hh ha))
  have hp := hc.2 (H \ A) A hn hne hd (Finset.sdiff_union_of_subset h')
  apply le_trans hp
  apply Finset.card_le_card
  apply Finset.Subset.trans _ (remark_contacts (b := 0) (H := H) ha)
  intro x hx
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_filter.mpr ⟨h₂, Or.inr h₁⟩

theorem Sufficient.closed (hb : Sufficient H b) (hc : IsClosedIn H C) :
    Sufficient C (restrictMarks C b) := by
  refine ⟨fun x hx => restrictMarks_zero _ _ hx, ?_⟩
  intro A ha hne
  apply le_trans (hb.2 A (Finset.Subset.trans ha hc.1) hne)
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx, hmark⟩ := Finset.mem_filter.mp hx
  have hxC := verts_mono ha hx
  refine Finset.mem_filter.mpr ⟨hx, ?_⟩
  rw [restrictMarks_apply hxC]
  rcases hmark with hm | hm
  · exact Or.inl hm
  obtain ⟨e, he, hxe⟩ := in_verts_iff.mp hm
  obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
  have heC := hc.2 e he (Finset.not_disjoint_iff.mpr ⟨x, hxe, hxC⟩)
  exact Or.inr (mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨heC, hn⟩) hxe)

theorem Sufficient.component (hb : Sufficient H b) (hc : C ∈ comps H) :
    Sufficient C (restrictMarks C b) :=
  hb.closed (isClosedIn_of_mem_comps hc)

theorem Sufficient.two_le_marked (hb : Sufficient H b) (hne : H.Nonempty) :
    2 ≤ ((verts H).filter fun x => 0 < b x).card := by
  simpa [verts] using hb.2 H (Finset.Subset.refl _) hne

theorem Sufficient.two_le_weight (hb : Sufficient H b) : 2 * ncomp H ≤ weight H b := by
  have hs : (comps H).biUnion verts ⊆ verts H := by
    intro x hx
    obtain ⟨C, hc, hx⟩ := Finset.mem_biUnion.mp hx
    exact verts_mono (isClosedIn_of_mem_comps hc).1 hx
  calc
    2 * ncomp H = ∑ _C ∈ comps H, 2 := by simp [ncomp_eq_card_comps, mul_comm]
    _ ≤ ∑ C ∈ comps H, ∑ x ∈ verts C, b x := by
      apply Finset.sum_le_sum
      intro C hc
      have h := (hb.component hc).two_le_marked (nonempty_of_mem_comps hc)
      rw [Finset.card_filter] at h
      apply le_trans h
      apply Finset.sum_le_sum
      intro x hx
      rw [restrictMarks_apply hx]
      split <;> omega
    _ = ∑ x ∈ (comps H).biUnion verts, b x :=
      (Finset.sum_biUnion (comps_pairwiseDisjoint H)).symm
    _ ≤ weight H b := Finset.sum_le_sum_of_subset hs

end PA757
