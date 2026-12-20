import OPL.Liu757.Blocks

/-!
Degree propagation for intact Liu blocks. Only the three finite table facts
use computation. The argument passing to a host has no bound on its order.
-/

namespace Descent

open Liu757 OpenProblemsLab.HY

set_option maxRecDepth 3000 in
private theorem table_minimum :
    ∀ t, ∀ i ∈ Block.interior, 2 ≤ deg (Block.base t) i := by
  decide +kernel

set_option maxRecDepth 3000 in
theorem table_end_edge :
    ∀ t, ∀ e ∈ Block.base t, ¬ e ⊆ Block.interior →
      ∃ i ∈ e, i ∈ Block.interior ∧ 3 ≤ deg (Block.base t) i := by
  decide +kernel

set_option maxRecDepth 3000 in
private theorem table_hub :
    ∀ t, ∀ i ∈ Block.interior, deg (Block.base t) i = 3 →
      ∃ e ∈ Block.base t, i ∈ e ∧
        ∃ j ∈ e, j ∈ Block.interior ∧ j ≠ i ∧ deg (Block.base t) j = 3 := by
  decide +kernel

variable {F : Family ℕ} {t : Fin 3} {g : Fin 9 → ℕ}

/-- At interior points every incident edge is a base edge, so an injective
labelling of the table preserves the degree exactly. -/
theorem degree_at_interior (hg : Function.Injective g) (hb : Block.edges g t ⊆ F)
    (hi : Inc F (Block.inside g) = Block.edges g t) {i : Fin 9} (hin : i ∈ Block.interior) :
    deg F (g i) = deg (Block.base t) i := by
  have hfilter : F.filter (g i ∈ ·) =
      ((Block.base t).filter (i ∈ ·)).image (Finset.image g) := by
    ext e
    constructor
    · intro he
      obtain ⟨hef, hei⟩ := Finset.mem_filter.mp he
      have he' : e ∈ Block.edges g t := by
        rw [← hi]
        exact mem_inc.mpr ⟨hef, Finset.not_disjoint_iff.mpr
          ⟨g i, hei, Finset.mem_image_of_mem g hin⟩⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he'
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hei
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, hg hji ▸ hj⟩)
    · intro he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hab, hai⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hb (Finset.mem_image_of_mem (Finset.image g) hab),
        Finset.mem_image_of_mem g hai⟩
  unfold deg
  rw [hfilter, Finset.card_image_of_injective _ (Finset.image_injective hg)]

/-- An intact block edge made up of low-degree points has no end. -/
theorem low_all (hg : Function.Injective g) (hb : Block.edges g t ⊆ F)
    (hi : Inc F (Block.inside g) = Block.edges g t) {e : Finset ℕ}
    (he : e ∈ Block.edges g t) (low : ∀ x ∈ e, deg F x ≤ 2) : e ⊆ Block.inside g := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
  apply Finset.image_subset_image
  by_contra h
  obtain ⟨i, hai, hin, hd⟩ := table_end_edge t a ha h
  have hle := low (g i) (Finset.mem_image_of_mem g hai)
  rw [degree_at_interior hg hb hi hin] at hle
  omega

/-- A degree-three hub surrounded only by low-degree points cannot be interior. -/
theorem hub_out (hg : Function.Injective g) (hb : Block.edges g t ⊆ F)
    (hi : Inc F (Block.inside g) = Block.edges g t) {h : ℕ} (hd : deg F h = 3)
    (low : ∀ e ∈ F, h ∈ e → ∀ x ∈ e, x ≠ h → deg F x ≤ 2) : h ∉ Block.inside g := by
  intro hh
  obtain ⟨i, hin, rfl⟩ := Finset.mem_image.mp hh
  rw [degree_at_interior hg hb hi hin] at hd
  obtain ⟨a, ha, hai, j, haj, hjn, hne, hjd⟩ := table_hub t i hin hd
  have hle := low (a.image g) (hb (Finset.mem_image_of_mem (Finset.image g) ha))
    (Finset.mem_image_of_mem g hai) (g j) (Finset.mem_image_of_mem g haj)
    (fun heq => hne (hg heq))
  rw [degree_at_interior hg hb hi hjn] at hle
  omega

/-- In particular, a leaf cannot be interior. -/
theorem inside_deg (hg : Function.Injective g) (hb : Block.edges g t ⊆ F)
    (hi : Inc F (Block.inside g) = Block.edges g t) {x : ℕ} (hx : x ∈ Block.inside g) :
    2 ≤ deg F x := by
  obtain ⟨i, hin, rfl⟩ := Finset.mem_image.mp hx
  rw [degree_at_interior hg hb hi hin]
  exact table_minimum t i hin

end Descent
