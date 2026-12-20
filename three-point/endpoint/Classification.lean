import EndpointMap
import RimAtFourteen
import RowChoice

/-!
## Characterization of the marked examples

A nontrivial edge partition sharing three points in a connected tight
family is possible exactly for the isomorphism type S1. No census of
equality cases is assumed.
-/

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1400000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f P Q : Pts} {s r a b c d x y z w : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

open Review757.S1 (IsS1)

variable [laws : Laws]
include laws

lemma Factored.markedAtTwo (o : Factored H A B x y z) (dx : deg B x = 2) : IsS1 H := by
  obtain ⟨g,e,b⟩ := o.model dx
  have m : y = g 1 ∧ z = g 2 ∨ z = g 1 ∧ y = g 2 := by
    have p : y ∈ ({g 1,g 2} : Pts) := by rw [← e]; simp
    have q : z ∈ ({g 1,g 2} : Pts) := by rw [← e]; simp
    have := o.toTriad.yz
    simp only [Finset.mem_insert,Finset.mem_singleton] at p q
    grind
  rcases m with ⟨u,v⟩|⟨u,v⟩
  · obtain ⟨h,i,j,l,_,a,_⟩ := o.shape
    apply Review757.S1.of_shape g x h i j l o.counts.1
    rw [o.toTriad.eq,a,b,u,v]
    rfl
  obtain ⟨h,i,j,l,_,a,_⟩ := o.flip.shape
  apply Review757.S1.of_shape g x h i j l o.counts.1
  rw [o.toTriad.eq,a,b,u,v]
  rfl

lemma Factored.marked (o : Factored H A B x y z) : IsS1 H := by
  rcases o.someTwo with u|u|u
  · exact o.markedAtTwo u
  · exact o.rot.markedAtTwo u
  exact o.rot.rot.markedAtTwo u

end Descent.Forward

namespace Review757
open Descent Descent.Forward OpenProblemsLab.HY Liu757
open S1 (IsS1)

variable {E A B : Fam}

/-- The exact split in the original definition, now with the two sides named. -/
structure Marked (E A B : Fam) : Prop where
  eq : E = A ∪ B
  dis : Disjoint A B
  ca : 2 ≤ A.card
  cb : 2 ≤ B.card
  cut : (verts A ∩ verts B).card = 3

lemma Marked.swap (m : Marked E A B) : Marked E B A :=
  ⟨m.eq.trans (Finset.union_comm ..),m.dis.symm,m.cb,m.ca,
    by rw [Finset.inter_comm]; exact m.cut⟩

lemma Marked.sub (m : Marked E A B) : A ⊆ E := by rw [m.eq]; exact Finset.subset_union_left

def SideSize (A B : Fam) : Prop := A.card = 4 ∧ (verts A).card = 7 ∧ (verts B).card = 10

lemma Marked.orientation (m : Marked E A B) (q : InQ E) (j : Joined E)
    (h : 3 * (verts E).card + E.card = 9 * τ E) :
    IsS1 E ∧ (SideSize A B ∨ SideSize B A) := by
  let _ : Laws := ⟨fun {_} l => Liu757.transversal_bound l,Liu757.propositionFour⟩
  obtain ⟨x,y,z,xy,xz,yz,inter⟩ := Finset.card_eq_three.mp m.cut
  have tri : Triad E A B x y z :=
    ⟨⟨q,Finset.Subset.refl _,by omega⟩,j,m.eq,m.dis,m.ca,m.cb,xy,xz,yz,inter⟩
  rcases orientTriad tri with o|o
  · exact ⟨o.marked,Or.inl ⟨o.counts.2.1,o.seven,o.counts.2.2.1⟩⟩
  exact ⟨o.marked,Or.inr ⟨o.counts.2.1,o.seven,o.counts.2.2.1⟩⟩

namespace S1
variable {f : ℕ → ℕ}

lemma support_card (inj : Set.InjOn f (↑V : Set ℕ)) (s : A ⊆ H) :
    (verts (send f A)).card = (verts A).card := by
  rw [sendSupport]
  exact Finset.card_image_iff.mpr (inj.mono (show (↑(verts A) : Set ℕ) ⊆ ↑V from
    fun _ m => by rw [← supported]; exact verts_mono s m))

lemma edge_card (inj : Set.InjOn f (↑V : Set ℕ)) (s : A ⊆ H) :
    (send f A).card = A.card := by
  apply Finset.card_image_iff.mpr
  intro e he d hd eq
  have get {a b : Pts} (m : a ∈ A) (n : b ∈ A) (u : a.image f = b.image f) : a ⊆ b := by
    intro i hi
    have r := Finset.mem_image_of_mem f hi
    rw [u] at r
    obtain ⟨l,ml,t⟩ := Finset.mem_image.mp r
    have v : l ∈ V := by rw [← supported]; exact subset_verts (s n) ml
    have w : i ∈ V := by rw [← supported]; exact subset_verts (s m) hi
    exact inj v w t ▸ ml
  exact Finset.Subset.antisymm (get he hd eq) (get hd he eq.symm)

lemma natural : Marked H left.toFinset right.toFinset := by
  obtain ⟨e,d,a,b,j⟩ := separated
  exact ⟨e,d,by omega,by omega,by rw [j]; decide⟩

lemma push (inj : Set.InjOn f (↑V : Set ℕ)) :
    Marked (send f H) (send f left.toFinset) (send f right.toFinset) := by
  have m := natural
  have a := edge_card inj m.sub
  have b := edge_card inj m.swap.sub
  have u : send f H = send f left.toFinset ∪ send f right.toFinset := by
    rw [m.eq,send,Finset.image_union]; rfl
  refine ⟨u,?_,by rw [a]; exact m.ca,by rw [b]; exact m.cb,?_⟩
  · have n := Finset.card_union_add_card_inter (send f left.toFinset) (send f right.toFinset)
    rw [← u,edge_card inj (Finset.Subset.refl _),m.eq,Finset.card_union_of_disjoint m.dis] at n
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  have n := Finset.card_union_add_card_inter (verts (send f left.toFinset)) (verts (send f right.toFinset))
  rw [← verts_union,← u,support_card inj (Finset.Subset.refl _),support_card inj m.sub,
    support_card inj m.swap.sub,m.eq,verts_union] at n
  have := Finset.card_union_add_card_inter (verts left.toFinset) (verts right.toFinset)
  have := m.cut
  omega

end S1

theorem classify (q : InQ E) (j : Joined E)
    (h : 3 * (verts E).card + E.card = 9 * τ E) :
    (∃ A B : Fam, E = A ∪ B ∧ Disjoint A B ∧ 2 ≤ A.card ∧ 2 ≤ B.card ∧
      (verts A ∩ verts B).card = 3) ↔ S1.IsS1 E := by
  constructor
  · rintro ⟨A,B,e,d,a,b,n⟩
    exact (Marked.orientation (E := E) (A := A) (B := B) ⟨e,d,a,b,n⟩ q j h).1
  rintro ⟨f,inj,rfl⟩
  have p := S1.push inj
  exact ⟨_,_,p.eq,p.dis,p.ca,p.cb,p.cut⟩

end Review757
#print axioms Review757.classify
