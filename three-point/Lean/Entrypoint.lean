import Descent
import Join
import ArmCost

/-!
From an R satisfying the conditions at the start of the descent,
construct the original host as well as its smaller replacement.
The seven fresh labels are chosen in this proof.
-/
namespace Descent
open Liu757 OpenProblemsLab.HY

/-- The hypotheses already available by the end of Section 3.
The proof only needs degree two around one designated pair. -/
structure Ready (R : Fam) (u v a b c d : ℕ) : Prop where
  q : InQ R
  gap : (verts R).card = R.card + 2
  slack : 3 * (verts R).card + R.card = 9 * τ R + 8
  large : 17 ≤ (verts R).card
  distinct : [u,v,a,b,c,d].Nodup
  leaves : ∀ l ∈ ({u,v,a,b,c,d} : Pts), deg R l = 1
  next : ∀ l ∈ ({u,v} : Pts), ∀ e ∈ R, l ∈ e → ∀ q ∈ e, q ≠ l → deg R q = 2
  avoid : ∀ T : Pts, Minimum R T → Disjoint T {u,v,a,b,c,d}
  obstruction : ∀ T : Pts, IsTransversal R T → T.card = τ R + 1 →
    (u ∈ T ∨ v ∈ T) → (a ∈ T ∨ b ∈ T) → (c ∈ T ∨ d ∈ T) → False

theorem fresh_seven (V : Pts) :
    ∃ h k j i x y z : ℕ, [h,k,j,i,x,y,z].Nodup ∧ Disjoint {h,k,j,i,x,y,z} V := by
  let m := V.sup id
  refine ⟨m+1,m+2,m+3,m+4,m+5,m+6,m+7,?_,?_⟩
  · simp [List.nodup_cons]
  apply Finset.disjoint_left.mpr
  intro a ha hav
  have hle : a ≤ m := Finset.le_sup (f := id) hav
  simp at ha
  omega

/-- A smaller example of the original separator problem, starting
directly from R. Its order is two less than that of R, hence nine less
than the originally reconstructed host. -/
theorem from_ready (bound : Bound) (prop4 : PropFour ℕ)
    {R : Fam} {u v a b c d : ℕ} (r : Ready R u v a b c d) :
    ∃ J : Fam, InQ J ∧ Joined J ∧ 14 < (verts J).card ∧
      (verts J).card + 2 = (verts R).card ∧ J.card + 2 = R.card ∧
      τ J = τ R ∧ 3 * (verts J).card + J.card = 9 * τ J ∧ Split J := by
  obtain ⟨h,k,j,i,x,y,z,nd,fresh⟩ := fresh_seven (verts R)
  let H := pencil h k j i x y z ∪ arms R x y z u v a b c d
  have hq : InQ H := joinQ r.q r.gap r.leaves r.distinct nd fresh
  obtain ⟨hv,hm⟩ := join_counts r.leaves nd fresh
  change (verts H).card = (verts R).card + 7 at hv
  change H.card = R.card + 7 at hm
  have lb : τ R + 4 ≤ τ H := join_cost nd fresh r.avoid r.obstruction r.leaves hq
  have ub := bound hq
  have hs := r.slack
  have hg := r.gap
  have hl := r.large
  have small := six_leaf_descent (H := H) bound prop4 rfl nd fresh r.distinct r.leaves r.next
    hg hq (by omega) (by omega) (by omega)
  obtain ⟨J,q,jo,sz,vj,mj,tj,eq,sp⟩ := small
  change (verts J).card + 9 = (verts H).card at vj
  change J.card + 9 = H.card at mj
  change τ J + 4 = τ H at tj
  exact ⟨J,q,jo,sz,by omega,by omega,by omega,eq,sp⟩

end Descent
#print axioms Descent.from_ready
