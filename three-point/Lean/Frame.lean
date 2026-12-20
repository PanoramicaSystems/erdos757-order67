import OPL.Liu757.Prescription
namespace Descent
open Liu757 OpenProblemsLab.HY
abbrev Fam := Family ℕ
abbrev Pts := Finset ℕ

def Split (H : Fam) : Prop :=
  ∃ P : Fam, P ⊆ H ∧ P.card = 4 ∧ 2 ≤ (H \ P).card ∧
    ((verts P) ∩ verts (H \ P)).card = 3

def FreePair (R : Fam) (b : ℕ) (S : Pts) : Prop :=
  ∀ e ∈ R, b ∈ e → Disjoint e S

structure Frame (A : ℕ → Fam) (L S : Pts) : Prop where
  sep : Disjoint L S
  size : 2 ≤ S.card
  vertsA : ∀ b, b ∉ L → b ∉ S → verts (A b) = insert b (L ∪ S)
  count : ∀ b, b ∉ L → b ∉ S → (A b).card = L.card
  privatePt : ∀ b, b ∉ L → b ∉ S → ∀ e ∈ A b, ¬Disjoint e L
  lift : ∀ b w (T : Pts), IsTransversal (A w) T →
    IsTransversal (A b) T ∨ (w ∈ T ∧ IsTransversal (A b) (insert b T))
  valid : ∀ b, b ∉ L → b ∉ S → ∀ R : Fam, InQ R → Disjoint L (verts R) →
    FreePair R b S → InQ (A b ∪ R)
  avoid : ∀ b, b ∉ L → b ∉ S → ∀ R : Fam, Disjoint L (verts R) →
    (∀ x ∈ insert b S, deg R x ≤ 1) →
    ∀ (t : Fin 3) (g : Fin 9 → ℕ), Function.Injective g →
    Block.edges g t ⊆ A b ∪ R → Inc (A b ∪ R) (Block.inside g) = Block.edges g t →
    Block.edges g t ⊆ R ∧ Disjoint (Block.inside g) (insert b (L ∪ S))
  split : ∀ b, b ∉ L → b ∉ S → ∀ R : Fam, Disjoint L (verts R) →
    2 ≤ R.card → (∀ x, deg (A b ∪ R) x ≠ 1) → Split (A b ∪ R)

end Descent
