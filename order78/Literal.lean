
/- Append only to a disposable copy after the unchanged transfer has compiled.
   Require both quantifiers, including doubles, without project predicates. -/
namespace IndependentOrder78

theorem bothBounds :
    (∀ A : Finset ℝ,
      (∀ B ⊆ A, B.card = 4 →
        5 ≤ (B.biUnion fun a => (B.filter (a < ·)).image (fun b => b - a)).card) →
      A.card = 78 →
      ∃ T ⊆ A, T.card = 44 ∧
        ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a ≤ b → c ≤ d →
          a + b = c + d → a = c ∧ b = d) ∧
    (∃ A : Finset ℝ,
      (∀ B ⊆ A, B.card = 4 →
        5 ≤ (B.biUnion fun a => (B.filter (a < ·)).image (fun b => b - a)).card) ∧
      A.card = 78 ∧
      ∀ T ⊆ A,
        (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a ≤ b → c ≤ d →
          a + b = c + d → a = c ∧ b = d) → T.card ≤ 44) :=
  PA757.Review.sharp78

#check @bothBounds
#print axioms bothBounds
end IndependentOrder78
