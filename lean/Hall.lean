module

public import CutModels

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.

Hall assignments with piece capacities. Both parts of the incidence relation
are finite sets, with no ambient finiteness or inhabitedness assumption.
-/

@[expose] public section

namespace PA757

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

/-- Distinct slots for every demand in a finite list of options. -/
theorem hall_capacity_slots {D : Finset ι} (options : ι → Finset β) (cap : β → ℕ)
    (hall : ∀ W ⊆ D, W.card ≤ ∑ C ∈ W.biUnion options, cap C) :
    ∃ f : ↥D → (Σ _ : β, ℕ), Function.Injective f ∧
      ∀ i : ↥D, (f i).1 ∈ options i ∧ (f i).2 < cap (f i).1 := by
  let slots : β → Finset ℕ := fun C => Finset.range (cap C)
  let family : ↥D → Finset (Σ _ : β, ℕ) := fun i => (options i).sigma slots
  have h : ∀ s : Finset ↥D, s.card ≤ (s.biUnion family).card := by
    intro s
    have hsub : s.image Subtype.val ⊆ D := by
      intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    have he : s.biUnion family = ((s.image Subtype.val).biUnion options).sigma slots := by
      ext z
      simp [family, Finset.mem_biUnion, Finset.mem_sigma, Finset.mem_image]
      grind
    rw [he, Finset.card_sigma]
    have hs := hall _ hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hs
    simpa [slots] using hs
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective family).mp h
  refine ⟨f, hinj, fun i => ?_⟩
  simpa [family, slots] using hf i

/-- A convenient form for gluing covers. Each piece gets a set of demands
within its capacity. A demand is assigned only where it has an option. -/
theorem hall_capacity {D : Finset ι} (options : ι → Finset β) (cap : β → ℕ)
    (hall : ∀ W ⊆ D, W.card ≤ ∑ C ∈ W.biUnion options, cap C) :
    ∃ a : β → Finset ι, (∀ C, (a C).card ≤ cap C) ∧
      (∀ C, ∀ i ∈ a C, i ∈ D ∧ C ∈ options i) ∧
      (∀ i ∈ D, ∃ C ∈ options i, i ∈ a C) ∧
      (∀ i C C', i ∈ a C → i ∈ a C' → C = C') := by
  obtain ⟨f, hinj, hf⟩ := hall_capacity_slots options cap hall
  let fiber : β → Finset ↥D := fun C => D.attach.filter fun i => (f i).1 = C
  let a : β → Finset ι := fun C => (fiber C).image Subtype.val
  have hmem {i : ι} {C : β} :
      i ∈ a C ↔ ∃ hi : i ∈ D, (f ⟨i, hi⟩).1 = C := by
    constructor
    · intro h
      obtain ⟨⟨j,hj⟩, hjf, rfl⟩ := Finset.mem_image.mp h
      exact ⟨hj, (Finset.mem_filter.mp hjf).2⟩
    · rintro ⟨hi,h⟩
      exact Finset.mem_image.mpr ⟨⟨i,hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, rfl⟩
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro C
    have h : (fiber C).card ≤ (Finset.range (cap C)).card := by
      apply Finset.card_le_card_of_injOn (fun i => (f i).2)
      · intro i hi
        have he : (f i).1 = C := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (he ▸ (hf i).2)
      · intro i hi j hj hij
        have hei : (f i).1 = C := (Finset.mem_filter.mp hi).2
        have hej : (f j).1 = C := (Finset.mem_filter.mp hj).2
        exact hinj (Sigma.ext (hei.trans hej.symm) (heq_of_eq hij))
    simpa [a, Finset.card_image_of_injective _ Subtype.val_injective] using h
  · intro C i hi
    obtain ⟨hD, rfl⟩ := hmem.mp hi
    exact ⟨hD, (hf ⟨i,hD⟩).1⟩
  · intro i hi
    exact ⟨_, (hf ⟨i,hi⟩).1, hmem.mpr ⟨hi,rfl⟩⟩
  · intro i C C' hi hi'
    obtain ⟨-, rfl⟩ := hmem.mp hi
    obtain ⟨-, rfl⟩ := hmem.mp hi'
    rfl

end PA757
