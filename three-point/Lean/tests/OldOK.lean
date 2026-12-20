import Verified

-- Candidate client. This must be compiled in the pinned environment.
-- Keep this independent of the names Separator, LeastHost, and Ready.
open Liu757 OpenProblemsLab.HY
namespace PrivateReview757

theorem exact_claim (h : Descent.EarlierReduction) :
    ∀ H : Finset (Finset ℕ),
      ¬ (InQ H ∧ Joined H ∧ 14 < (verts H).card ∧
      3 * (verts H).card + H.card = 9 * τ H ∧
      ∃ A B : Finset (Finset ℕ), H = A ∪ B ∧ Disjoint A B ∧
        2 ≤ A.card ∧ 2 ≤ B.card ∧ (verts A ∩ verts B).card = 3) :=
  Descent.exclusion_if_reduced h

end PrivateReview757
#print axioms PrivateReview757.exact_claim
