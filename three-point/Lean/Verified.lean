import Statement
import OPL.Liu757.Final

/-!
# Main results

These use the proofs of the two Liu theorems. There are no theorem
parameters for the block principle or the transversal bound here.
The final corollary states the remaining hand reduction explicitly.
-/

namespace Descent
open Liu757 OpenProblemsLab.HY

private theorem liuBound : Bound := fun {_} h => Liu757.transversal_bound h

/-- Descent in the actual host. No choice of path, no degree cap on the
first high vertex and no minimality premise are required. -/
theorem verified_descent
    {H R : Fam} {h k j i x y z u v a b c d : ℕ}
    (shape : H = pencil h k j i x y z ∪ arms R x y z u v a b c d)
    (nd : [h,k,j,i,x,y,z].Nodup) (fresh : Disjoint {h,k,j,i,x,y,z} (verts R))
    (old : [u,v,a,b,c,d].Nodup)
    (leaves : ∀ l ∈ ({u,v,a,b,c,d} : Pts), deg R l = 1)
    (nbrs : ∀ l ∈ ({u,v} : Pts), ∀ e ∈ R, l ∈ e → ∀ q ∈ e, q ≠ l → deg R q = 2)
    (rgap : (verts R).card = R.card + 2)
    (hq : InQ H) (tight : 3 * (verts H).card + H.card = 9 * τ H)
    (big : 24 ≤ (verts H).card) : Smaller H := by
  have gap : (verts H).card = H.card + 2 := by
    rw [shape]
    obtain ⟨hv,hm⟩ := join_counts leaves nd fresh
    omega
  exact six_leaf_descent liuBound Liu757.propositionFour shape nd fresh old leaves
    nbrs rgap hq gap tight big

/-- Equivalent route beginning with the cover constraints on R at the
end of Section 3. This includes a proof of the reconstruction step. -/
theorem verified_from_residual {R : Fam} {u v a b c d : ℕ}
    (r : Ready R u v a b c d) :
    ∃ J : Fam, InQ J ∧ Joined J ∧ 14 < (verts J).card ∧
      (verts J).card + 2 = (verts R).card ∧ J.card + 2 = R.card ∧
      τ J = τ R ∧ 3 * (verts J).card + J.card = 9 * τ J ∧
      ∃ A B : Fam, J = A ∪ B ∧ Disjoint A B ∧ A.card = 4 ∧ 2 ≤ B.card ∧
        (verts A ∩ verts B).card = 3 := by
  obtain ⟨J,q,jo,sz,vj,mj,tj,eq,sp⟩ := from_ready liuBound Liu757.propositionFour r
  exact ⟨J,q,jo,sz,vj,mj,tj,eq,sides sp⟩

/-- The contradiction used at the end of the hand proof. -/
theorem verified_no_least {H R : Fam} {u v a b c d : ℕ} (least : LeastHost H)
    (order : (verts H).card = (verts R).card + 7) (r : Ready R u v a b c d) :
    False := least_impossible liuBound Liu757.propositionFour least order r

/-- Conditional only. EarlierReduction is not declared as an axiom.
It is the part of the hand argument preceding the descent. -/
theorem exclusion_if_reduced (earlier : EarlierReduction) :
    ∀ H : Fam, ¬ Separator H :=
  conditional_exclusion liuBound Liu757.propositionFour earlier

end Descent

#print axioms Liu757.transversal_bound
#print axioms Liu757.propositionFour
#print axioms Descent.verified_descent
#print axioms Descent.verified_from_residual
#print axioms Descent.verified_no_least
#print axioms Descent.exclusion_if_reduced
