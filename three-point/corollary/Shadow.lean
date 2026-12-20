import ShadowProof
import Completion

/-! Optional consequences for the shadow graph on the original ground. -/
namespace Descent
open Liu757 OpenProblemsLab.HY

private theorem liuInputs : Forward.Laws :=
  ⟨fun {_} h => Liu757.transversal_bound h,Liu757.propositionFour⟩

theorem shadow_connectivity_four {E : Fam} (q : InQ E) (j : Joined E)
    (big : 14 < (verts E).card) (eq : 3 * (verts E).card + E.card = 9 * τ E) :
    (∀ X Y, Shadow.Sides E (verts E) X Y → 4 ≤ (verts E \ (X ∪ Y)).card) ∧
    ∃ X Y, Shadow.Sides E (verts E) X Y ∧ (verts E \ (X ∪ Y)).card = 4 := by
  let _ := liuInputs
  have h : Forward.State E (verts E) 0 := ⟨q,Finset.Subset.refl _,by omega⟩
  exact ⟨fun _ _ => Shadow.atLeast h j big,Shadow.attained h j big⟩

theorem shadow_cut_bound {E : Fam} {V X Y : Pts} (q : InQ E) (sub : verts E ⊆ V)
    (big : 14 < V.card) (s : Shadow.Sides E V X Y) (small : (V \ (X ∪ Y)).card ≤ 3) :
    9 * τ E + 3 ≤ 4 * V.card := by
  let _ := liuInputs
  exact Shadow.cutBound q sub big s small

end Descent
#print axioms Descent.shadow_connectivity_four
#print axioms Descent.shadow_cut_bound
