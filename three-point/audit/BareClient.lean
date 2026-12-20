import ExactClient
import Equivalence

namespace Wording757

theorem no_example : ∀ H : Finset (Finset ℕ), ¬ forbidden H :=
  fun H h => PrivateReview757.exact_claim H (translate.mp h)

end Wording757
#print axioms Wording757.no_example
