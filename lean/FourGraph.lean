module

public import Mathlib

/-!
Pan Arabica Systems, private, 12 December 2026.
Abstract coloured-link graph for the four independent marks lemma.
A link has a marked label and two unmarked ends. A side is an old
unmarked triple. No graph enumeration or native evaluation is used.
-/

@[expose] public section
namespace PA757.Four

/-- The local incidence laws of the coloured-link graph. -/
structure Paint (C V : Type*) where
  E : C → V → V → Prop
  S : V → V → V → Prop
  rev : ∀ {i a b}, E i a b → E i b a
  ne : ∀ {i a b}, E i a b → a ≠ b
  unique : ∀ {i a b c}, E i a b → E i a c → b = c
  mono : ∀ {i j a b}, E i a b → E j a b → i = j
  two : ∀ {i a b c d e f}, E i a b → E i c d → a ≠ c → a ≠ d → E i e f →
    e = a ∨ e = b ∨ e = c ∨ e = d
  three : ∀ {i j k l x a b c d}, E i x a → E j x b → E k x c → E l x d →
    i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k
  s12 : ∀ {a b c}, S a b c → S b a c
  s23 : ∀ {a b c}, S a b c → S a c b
  last : ∀ {a b c d}, S a b c → S a b d → c = d
  apart : ∀ {a b c i}, S a b c → E i a b → False
  ends : ∀ {a b c i j k x y z}, S a b c → E i a x → E j a y → E k a z →
    i ≠ j → k = i ∨ k = j

variable {C V : Type*}

def D4 (i j k l : C) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

def D6 (a b c d e f : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
  b ≠ f ∧ c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f

namespace Paint

variable (G : Paint C V)

def Star (i j k : C) : Prop :=
  ∃ x a b c, G.E i x a ∧ G.E j x b ∧ G.E k x c ∧ G.S a b c

/-- A four-cycle, with its repeated colour listed first. -/
def Rect (i j k : C) : Prop :=
  ∃ a b c d, G.E i a b ∧ G.E i c d ∧ G.E j a c ∧ G.E k b d

def Witness (i j k : C) : Prop :=
  G.Star i j k ∨ G.Rect i j k ∨ G.Rect j i k ∨ G.Rect k i j

/-- The eight links on a bipartition {a,d,e}, {b,c,f}, with af absent. -/
def Block (P : C → Prop) : Prop :=
  ∃ i j k l, P i ∧ P j ∧ P k ∧ P l ∧ D4 i j k l ∧
    ∃ a b c d e f, D6 a b c d e f ∧
      G.E i a b ∧ G.E i c d ∧ G.E j a c ∧ G.E j b e ∧
      G.E k b d ∧ G.E k e f ∧ G.E l c e ∧ G.E l d f

variable {G} {i j k l : C} {a b c d e f x y z : V}

theorem notSame (ha : G.E i a b) (hb : G.E j a c) (h : i ≠ j) : b ≠ c := by
  rintro rfl
  exact h (G.mono ha hb)

theorem endsNe (h : G.S a b c) (h₁ : G.E i x a) (h₂ : G.E j y a)
    (h₃ : G.E k z a) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : False := by
  rcases G.ends h (G.rev h₁) (G.rev h₂) (G.rev h₃) ij with hi|hj
  · exact ik hi.symm
  · exact jk hj.symm

theorem full (hi : G.E i x a) (hj : G.E j x b) (hk : G.E k x c)
    (hl : G.E l x d) (h : D4 i j k l) : False := by
  obtain ⟨ij,ik,il,jk,jl,kl⟩ := h
  rcases G.three hi hj hk hl ij ik jk with h|h|h <;> grind

/-- Two links of one colour which both avoid a third link's initial
vertex must coincide as unordered pairs. -/
theorem sameAway (h : G.E i x y) (ha : G.E i a b) (hc : G.E i c d)
    (xa : x ≠ a) (xc : x ≠ c) (xb : x ≠ b) (xd : x ≠ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases G.two h ha xa xb hc with rfl|rfl|rfl|rfl
  · exact (xc rfl).elim
  · exact (xd (G.unique (G.rev h) hc)).elim
  · exact Or.inl ⟨rfl, G.unique ha hc⟩
  · exact Or.inr ⟨G.unique (G.rev ha) hc, rfl⟩

theorem corners (h₁ : G.E i a b) (h₂ : G.E i c d)
    (h₃ : G.E j a c) (h₄ : G.E k b d) (h : i ≠ j) : D4 a b c d := by
  refine ⟨G.ne h₁, G.ne h₃, ?_, notSame h₁ h₃ h, G.ne h₄, G.ne h₂⟩
  rintro rfl
  exact notSame (G.rev h₂) h₃ h rfl

theorem Rect.flip (h : G.Rect i j k) : G.Rect i k j := by
  obtain ⟨a,b,c,d,hab,hcd,hac,hbd⟩ := h
  exact ⟨b,a,d,c,G.rev hab,G.rev hcd,hbd,hac⟩

theorem Witness.swap (h : G.Witness i j k) : G.Witness j i k := by
  rcases h with ⟨x,a,b,c,ha,hb,hc,hs⟩|h|h|h
  · exact Or.inl ⟨x,b,a,c,hb,ha,hc,G.s12 hs⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h.flip))

theorem Witness.flip (h : G.Witness i j k) : G.Witness i k j := by
  rcases h with ⟨x,a,b,c,ha,hb,hc,hs⟩|h|h|h
  · exact Or.inl ⟨x,a,c,b,ha,hc,hb,G.s23 hs⟩
  · exact Or.inr (Or.inl h.flip)
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

end Paint
end PA757.Four
