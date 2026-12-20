import Residual
import Rejoin
import Statement

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

variable [laws : Laws]
include laws

lemma Whole.available (p : Whole E t g) (s' : State E V s) (small : s ≤ 8)
    (i : x ∈ Block.inside g) : Available E x := by
  obtain ⟨T,u⟩ := (s'.q.clean.mono (del_subset E (Block.inside g))).opt
  obtain ⟨S,h,c,v⟩ := p.rem.prescribe _ i
  have := (p.strip s' small).2.1
  have := u.2
  exact ⟨_,opt (p.recombine u.1 v) ((Finset.card_union_le ..).trans (by omega)),Finset.mem_union_right _ h⟩

namespace Pattern
variable (p : Pattern R u v a b c d)
include p

lemma rebuild : ∃ J : Fam, Separator J ∧ (verts J).card = (verts R).card + 7 ∧ R ⊆ J ∧
    ∀ e ∈ J, e ∉ R → ∀ i ∈ e, i ∈ verts R → i ∈ ({u,v,a,b,c,d} : Pts) := by
  obtain ⟨h,k,j,i,x,y,z,nd,fr⟩ := fresh_seven (verts R)
  let G := arms R x y z u v a b c d
  let J := pencil h k j i x y z ∪ G
  have q : InQ J := Rejoin.joinQ p.h.q p.one.ap p.two.ap p.three.ap p.supported p.distinct nd fr
  obtain ⟨vc,mc⟩ := Rejoin.join_counts p.supported nd fr
  change (verts J).card = _ at vc
  change J.card = _ at mc
  have lb : τ R + 4 ≤ τ J := Rejoin.join_cost nd fr p.avoid p.obstruction p.supported q
  have := p.h.eq
  have := p.gap
  have := p.large
  have rg : R ⊆ G := ((Finset.subset_insert ..).trans (Finset.subset_insert ..)).trans
    (Finset.subset_insert ..)
  obtain ⟨_,jo,eq,no⟩ := finish_host Laws.bound Laws.four q (Finset.Subset.refl _)
    (by omega) (by omega) (by omega)
  have split : Split J := by
    obtain ⟨_,_,_,hf⟩ := Rejoin.Join.stage p.supported nd fr
    have := Finset.card_le_card rg
    simp [List.nodup_cons] at nd
    have fm := pencil_frame (h := h) (k := k) (j := j) (i := i) (y := y) (z := z)
      (by simp [List.nodup_cons]; grind)
    exact fm.split x (by simp; grind) (by simp; grind) G hf (by omega) no
  refine ⟨J,output q jo (by omega) eq split,vc,rg.trans Finset.subset_union_right,?_⟩
  intro e he n l le lv
  have n' : l ∉ ({h,k,j,i,x,y,z} : Pts) := fun u' => Finset.disjoint_left.mp fr u' lv
  rcases Finset.mem_union.mp he with pen|arm
  · have h' := subset_verts pen le
    rw [Attach.pencil_verts] at h'
    exact (n' h').elim
  simp only [G,arms,Finset.mem_insert] at arm
  rcases arm with rfl|rfl|rfl|arm
  all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at le n' ⊢; grind

lemma defend (b' : Whole E t g) (sub : E ⊆ R)
    (out : ∀ l ∈ ({u,v,a,b,c,d} : Pts), l ∉ Block.inside g)
    (ex : ∀ e ∈ R, e ∉ E → ¬ Disjoint e (Block.inside g) → e = f) : False := by
  obtain ⟨J,h,_,s',edges⟩ := p.rebuild
  have tight : State J (verts J) 0 := ⟨h.1,Finset.Subset.refl _,by rw [h.2.2.2.1,add_zero]⟩
  apply tight.block (f := f) b' (sub.trans s')
  intro e he ne hi
  by_cases r' : e ∈ R
  · exact ex e r' ne hi
  obtain ⟨l,le,li⟩ := Finset.not_disjoint_iff.mp hi
  exact (out l (edges e he r' l le (verts_mono sub (b'.rem.used li))) li).elim

lemma noIntact (b' : Whole R t g) : False := by
  apply p.defend (f := ∅) b' (Finset.Subset.refl _)
  · intro i hi ii
    exact p.forced i hi (b'.available p.h (by decide) ii)
  exact fun _ u' n => (n u').elim

lemma smaller (least : LeastHost H) (lt : (verts R).card + 7 < (verts H).card) : False := by
  obtain ⟨J,h,vj,_⟩ := p.rebuild
  have := least.2 J h
  omega

end Pattern

lemma residual_exists (sep : Separator H) :
    ∃ (R : Fam) (u v a b c d : ℕ), (verts H).card = (verts R).card + 7 ∧ Pattern R u v a b c d := by
  obtain ⟨q,j,gt,eq,A,B,h,dis,ca,cb,ci⟩ := sep
  obtain ⟨x,y,z,xy,xz,yz,i⟩ := Finset.card_eq_three.mp ci
  have k : Cut H A B x y z := ⟨⟨q,Finset.Subset.refl _,by omega⟩,j,gt,h,dis,ca,cb,xy,xz,yz,i⟩
  rcases orientCut k with o|o
  · exact o.residual
  exact o.residual

