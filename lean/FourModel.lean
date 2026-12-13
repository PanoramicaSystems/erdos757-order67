module

public import FourGraph
public import LowAPI

/-!
Pan Arabica Systems, private, 12 December 2026.
Realising the incidence laws in a linear triple system.
-/
@[expose] public section
open E757
namespace PA757.Four

variable {α : Type*} [DecidableEq α] {H : System α} {I : Finset α}
    {i j k l a b c d e f x y z : α}

structure Marks (H : System α) (I : Finset α) : Prop where
  linear : IsL3 H
  subcubic : Subcubic H
  low : ∀ i ∈ I, deg H i ≤ 2
  sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ (adjGraph H).Adj i j

def Col (H : System α) (I : Finset α) (i a b : α) : Prop :=
  i ∈ I ∧ ({i,a,b} : Finset α) ∈ H

def Old (H : System α) (I : Finset α) (a b c : α) : Prop :=
  a ∉ I ∧ b ∉ I ∧ c ∉ I ∧ ({a,b,c} : Finset α) ∈ H

theorem t12 (h : ({a,b,c} : Finset α) ∈ H) : ({b,a,c} : Finset α) ∈ H := by
  rwa [Finset.insert_comm]

theorem t23 (h : ({a,b,c} : Finset α) ∈ H) : ({a,c,b} : Finset α) ∈ H := by
  rwa [Finset.pair_comm]

theorem t31 (h : ({a,b,c} : Finset α) ∈ H) : ({c,a,b} : Finset α) ∈ H := t12 (t23 h)

theorem t13 (h : ({a,b,c} : Finset α) ∈ H) : ({c,b,a} : Finset α) ∈ H := t23 (t31 h)

theorem lastEq (hl : IsL3 H) (h₁ : ({a,b,c} : Finset α) ∈ H)
    (h₂ : ({a,b,d} : Finset α) ∈ H) : c = d := by
  obtain ⟨ab,ac,bc⟩ := triple_ne hl h₁
  have h := eq_of_two_common hl h₁ h₂ ab (by simp) (by simp) (by simp) (by simp)
  have hc : c ∈ ({a,b,d} : Finset α) := h ▸ (show c ∈ ({a,b,c} : Finset α) by simp)
  simpa [ac.symm,bc.symm] using hc

namespace Marks
variable (g : Marks H I)
include g

theorem outside (h : Col H I i a b) : a ∉ I := by
  intro ha
  have ne := (triple_ne g.linear h.2).1
  exact g.sep i h.1 a ha ne (adj_iff_incident.mpr ⟨ne, _, h.2, by simp, by simp⟩)

theorem different (h₁ : Col H I i a b) (h₂ : Col H I j c d) (ij : i ≠ j) :
    ({i,a,b} : Finset α) ≠ {j,c,d} := by
  intro he
  have hm : i ∈ ({j,c,d} : Finset α) := he ▸ (show i ∈ ({i,a,b} : Finset α) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h|rfl|rfl
  · exact ij h
  · exact g.outside h₂ h₁.1
  · exact g.outside ⟨h₂.1,t23 h₂.2⟩ h₁.1

theorem two (h₁ : Col H I i a b) (h₂ : Col H I i c d) (hac : a ≠ c) (had : a ≠ d)
    (h : Col H I i e f) : e = a ∨ e = b ∨ e = c ∨ e = d := by
  have hai := (triple_ne g.linear h₁.2).1.symm
  have hei := (triple_ne g.linear h.2).1.symm
  have ne : ({i,a,b} : Finset α) ≠ {i,c,d} := by
    intro he
    have hm : a ∈ ({i,c,d} : Finset α) := he ▸ (show a ∈ ({i,a,b} : Finset α) by simp)
    simp [hai,hac,had] at hm
  have hm : e ∈ ({i,e,f} : Finset α) := by simp
  rcases eq_of_two_of_deg (g.low i h.1) h₁.2 h₂.2 (by simp) (by simp) ne h.2
      (by simp) with eq|eq
  · rw [eq] at hm
    simp [hei] at hm
    tauto
  · rw [eq] at hm
    simp [hei] at hm
    tauto

theorem three (h₁ : Col H I i x a) (h₂ : Col H I j x b)
    (h₃ : Col H I k x c) (h₄ : Col H I l x d) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    l = i ∨ l = j ∨ l = k := by
  rcases eq_of_three_of_deg (g.subcubic x) h₁.2 h₂.2 h₃.2 (by simp) (by simp) (by simp)
      (g.different h₁ h₂ ij) (g.different h₁ h₃ ik) (g.different h₂ h₃ jk)
      h₄.2 (by simp) with eq|eq|eq
  · exact Or.inl (Classical.byContradiction fun h => g.different h₄ h₁ h eq)
  · exact Or.inr (Or.inl (Classical.byContradiction fun h => g.different h₄ h₂ h eq))
  · exact Or.inr (Or.inr (Classical.byContradiction fun h => g.different h₄ h₃ h eq))

omit g in
theorem old_ne (s : Old H I a b c) (h : Col H I i x y) :
    ({a,b,c} : Finset α) ≠ {i,x,y} := by
  intro eq
  have hi : i ∈ ({a,b,c} : Finset α) := eq.symm ▸ (show i ∈ ({i,x,y} : Finset α) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact s.1 h.1
  · exact s.2.1 h.1
  · exact s.2.2.1 h.1

theorem ends (s : Old H I a b c) (h₁ : Col H I i a x)
    (h₂ : Col H I j a y) (h₃ : Col H I k a z) (ij : i ≠ j) : k = i ∨ k = j := by
  rcases eq_of_three_of_deg (g.subcubic a) s.2.2.2 h₁.2 h₂.2 (by simp) (by simp) (by simp)
    (old_ne s h₁) (old_ne s h₂) (g.different h₁ h₂ ij) h₃.2 (by simp) with h|h|h
  · exact (old_ne s h₃ h.symm).elim
  · exact Or.inl (Classical.byContradiction fun e => g.different h₃ h₁ e h)
  · exact Or.inr (Classical.byContradiction fun e => g.different h₃ h₂ e h)

def graph : Paint α α where
  E := Col H I
  S := Old H I
  rev h := ⟨h.1,t23 h.2⟩
  ne h := (triple_ne g.linear h.2).2.2
  unique h h' := lastEq g.linear h.2 h'.2
  mono h h' := lastEq g.linear (t23 (t12 h.2)) (t23 (t12 h'.2))
  two := g.two
  three := g.three
  s12 h := ⟨h.2.1,h.1,h.2.2.1,t12 h.2.2.2⟩
  s23 h := ⟨h.1,h.2.2.1,h.2.1,t23 h.2.2.2⟩
  last h h' := lastEq g.linear h.2.2.2 h'.2.2.2
  apart h e := old_ne h e (eq_of_two_common g.linear h.2.2.2 e.2
    (triple_ne g.linear h.2.2.2).1 (by simp) (by simp) (by simp) (by simp))
  ends := g.ends
end Marks
end PA757.Four
