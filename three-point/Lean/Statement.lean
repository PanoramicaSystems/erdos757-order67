import Entrypoint

/-! A direct statement of the output, spelling out both sides of the partition.
The minimality condition only concerns hosts of the separator problem. -/

namespace Descent
open Liu757 OpenProblemsLab.HY

def Separator (H : Fam) : Prop :=
  InQ H ∧ Joined H ∧ 14 < (verts H).card ∧
  3 * (verts H).card + H.card = 9 * τ H ∧
  ∃ A B : Fam, H = A ∪ B ∧ Disjoint A B ∧ 2 ≤ A.card ∧ 2 ≤ B.card ∧
    (verts A ∩ verts B).card = 3

theorem sides {J : Fam} (sp : Split J) :
    ∃ A B : Fam, J = A ∪ B ∧ Disjoint A B ∧ A.card = 4 ∧ 2 ≤ B.card ∧
      (verts A ∩ verts B).card = 3 := by
  obtain ⟨A,sub,ca,cb,meet⟩ := sp
  exact ⟨A,J \ A,(Finset.union_sdiff_of_subset sub).symm,
    Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha),ca,cb,meet⟩

theorem output {J : Fam} (q : InQ J) (jo : Joined J) (big : 14 < (verts J).card)
    (tight : 3 * (verts J).card + J.card = 9 * τ J) (sp : Split J) : Separator J := by
  obtain ⟨A,B,e,d,ca,cb,m⟩ := sides sp
  exact ⟨q,jo,big,tight,A,B,e,d,by omega,cb,m⟩

/-- This is the interface to the earlier hand reduction. It mentions only
one *least* host and is not an extra mathematical axiom. -/
def LeastHost (H : Fam) : Prop :=
  Separator H ∧ ∀ J : Fam, Separator J → (verts H).card ≤ (verts J).card

theorem least_impossible (bound : Bound) (prop4 : PropFour ℕ)
    {H R : Fam} {u v a b c d : ℕ} (least : LeastHost H)
    (order : (verts H).card = (verts R).card + 7) (r : Ready R u v a b c d) :
    False := by
  obtain ⟨J,q,jo,big,vj,_,_,tight,sp⟩ := from_ready bound prop4 r
  have := least.2 J (output q jo big tight sp)
  omega

/-- Exact missing implication required for a full formal exclusion. -/
def EarlierReduction : Prop :=
  ∀ H : Fam, LeastHost H →
    ∃ (R : Fam) (u v a b c d : ℕ), (verts H).card = (verts R).card + 7 ∧ Ready R u v a b c d

/-- Explicitly conditional on EarlierReduction. -/
theorem conditional_exclusion (bound : Bound) (prop4 : PropFour ℕ)
    (earlier : EarlierReduction) : ∀ H : Fam, ¬ Separator H := by
  intro H h
  let P : ℕ → Prop := fun n => ∃ G : Fam, Separator G ∧ (verts G).card = n
  have hex : ∃ n, P n := ⟨_,H,h,rfl⟩
  classical
  obtain ⟨M,hm,v⟩ := Nat.find_spec hex
  have least : LeastHost M := by
    refine ⟨hm,fun J hj => ?_⟩
    rw [v]
    exact Nat.find_min' hex ⟨J,hj,rfl⟩
  obtain ⟨R,u,w,a,b,c,d,order,r⟩ := earlier M least
  exact least_impossible bound prop4 least order r

end Descent
