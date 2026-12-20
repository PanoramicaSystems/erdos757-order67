import Verified
import ReductionProof

/-! Instantiation by the original Liu proofs and application of the
conditional theorem from Verified.lean. No new assumptions. -/
namespace Descent
open Liu757

theorem earlier_reduction : EarlierReduction :=
  @Forward.reduction ⟨fun {_} h => Liu757.transversal_bound h, Liu757.propositionFour⟩

theorem complete_exclusion : ∀ H : Fam, ¬ Separator H :=
  exclusion_if_reduced earlier_reduction

end Descent

#print axioms Descent.earlier_reduction
#print axioms Descent.complete_exclusion
#print Descent.earlier_reduction
#print Descent.complete_exclusion
