import Application

/-! A common transport lemma for natural-number witnesses. -/
namespace Progression757
open Descent
open scoped Pointwise

def toZ : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩

noncomputable def toR : ℕ ↪ ℝ := ⟨Nat.cast,Nat.cast_injective⟩
noncomputable def intR : ℤ ↪ ℝ := ⟨Int.cast,Int.cast_injective⟩

lemma transport (U : Finset ℕ) :
    (U.map toZ - U.map toZ).map intR ⊆ U.map toR - U.map toR := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hr
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hi
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
  refine Finset.mem_sub.mpr ⟨toR x,Finset.mem_map.mpr ⟨x,hx,rfl⟩,
    toR y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,?_⟩
  change (x : ℝ) - (y : ℝ) = (((x : ℤ) - (y : ℤ) : ℤ) : ℝ)
  simp

theorem real_admissible {V : Finset ℕ}
    (differences : ∀ U ∈ V.powersetCard 4, 11 ≤ (U.map toZ - U.map toZ).card) :
    Is45 (V.map toR : Set ℝ) := by
  intro B sub card
  have h := (V.map toR).finite_toSet.subset sub
  have m : h.toFinset ⊆ V.map toR := by
    intro x hx
    exact sub (h.mem_toFinset.mp hx)
  obtain ⟨U,eq⟩ := Transfer.recover toR (S := h.toFinset) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (m hx)
    exact ⟨i,rfl⟩)
  rw [← eq,Finset.map_subset_map] at m
  rw [Set.ncard_eq_toFinset_card B h,← eq,Finset.card_map] at card
  have n := differences U (Finset.mem_powersetCard.mpr ⟨m,card⟩)
  rw [← h.coe_toFinset,← eq,← Finset.coe_sub,Set.ncard_coe_finset]
  have l := Finset.card_le_card (transport U)
  rw [Finset.card_map] at l
  exact n.trans l

end Progression757
