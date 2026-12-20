import Completion
open Liu757 OpenProblemsLab.HY

namespace WitnessControl

-- A valid consequence with an overly restrictive order condition.
theorem above23 :
    ∀ H : Finset (Finset ℕ),
      ¬ (InQ H ∧ Joined H ∧ 23 < (verts H).card ∧
      3 * (verts H).card + H.card = 9 * τ H ∧
      ∃ A B : Finset (Finset ℕ), H = A ∪ B ∧ Disjoint A B ∧
        2 ≤ A.card ∧ 2 ≤ B.card ∧ (verts A ∩ verts B).card = 3) := by
  rintro H ⟨q,j,n,t,p⟩
  exact Descent.complete_exclusion H ⟨q,j,by omega,t,p⟩

end WitnessControl
