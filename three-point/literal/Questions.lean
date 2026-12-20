import OPL.Liu757.Imports

/-!
## The two supplementary questions in direct terms

Only the original list of Mathlib imports is used. The graph is fixed before any
vertices are deleted. A path means the reflexive transitive closure of adjacency
on the retained vertices. The real-set condition counts positive distances.
-/
namespace Questions757

section Paths
variable {α : Type} [DecidableEq α]

def step (r : α → α → Prop) (V C : Finset α) (x y : α) : Prop :=
  x ∈ V \ C ∧ y ∈ V \ C ∧ r x y

def separates (r : α → α → Prop) (V C : Finset α) : Prop :=
  C ⊆ V ∧ ∃ x ∈ V \ C, ∃ y ∈ V \ C, ¬ Relation.ReflTransGen (step r V C) x y

def connectivity (r : α → α → Prop) (V : Finset α) (k : ℕ) : Prop :=
  IsLeast {n : ℕ | ∃ C, separates r V C ∧ C.card = n} k

end Paths

def adjacent (E : Finset (Finset ℕ)) (x y : ℕ) : Prop :=
  x ≠ y ∧ ∃ e ∈ E, x ∈ e ∧ y ∈ e

noncomputable def distances (U : Finset ℝ) : Finset ℝ :=
  ((U ×ˢ U).image (fun p => |p.1 - p.2|)).erase 0

def admissible (F : Finset ℝ) : Prop :=
  ∀ U ⊆ F, U.card = 4 → 5 ≤ (distances U).card

def apAdjacent (F : Finset ℝ) (x y : ℝ) : Prop :=
  x ≠ y ∧ ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, a < b ∧ b < c ∧ a + c = 2 * b ∧
    x ∈ ({a,b,c} : Finset ℝ) ∧ y ∈ ({a,b,c} : Finset ℝ)

def uniqueSums (S : Finset ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d

def largest (F : Finset ℝ) (m : ℕ) : Prop :=
  IsGreatest {j : ℕ | ∃ S ⊆ F, uniqueSums S ∧ S.card = j} m

def possible (n : ℕ) : Set ℕ :=
  {m | ∃ F : Finset ℝ, F.card = n ∧ admissible F ∧
    (∃ C, separates (apAdjacent F) F C ∧ C.card ≤ 3) ∧ largest F m}

end Questions757
