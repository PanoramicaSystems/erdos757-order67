import Layer

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}

variable {S : Pts}

structure Branch (R D N : Fam) (S : Pts) (u x s : ℕ) : Prop where
  lower : AfterLeaf R D S u
  eq : N = del D {x}
  outside : x ∉ S
  vx : x ∈ verts D
  h : State N (verts N) s
  slack : s + deg D x = 10
  gap : (verts N).card = N.card + 1 + deg D x
  vc : (verts N).card + 2 = (verts R).card
  cost : τ N + 1 = τ R
  live : ∀ i ∈ S.erase u, deg N i = 1
  bad : ∀ i ∈ S.erase u, Forced N i

lemma Branch.sub (p : Branch R D N S u x s) : N ⊆ D := by rw [p.eq]; exact del_subset ..
lemma Branch.off (p : Branch R D N S u x s) : x ∉ verts N := by rw [p.eq]; exact noSelf _ _
lemma Branch.lift (p : Branch R D N S u x s) (t : IsTransversal N T) :
    IsTransversal D (insert x T) := by rw [p.eq] at t; exact restore t

variable [laws : Laws]
include laws

lemma Field.branch (p : Field R S) (sz : 5 ≤ S.card) (us : u ∈ S)
    (he : e ∈ R) (ue : u ∈ e) (xe : x ∈ e) (xu : x ≠ u) :
    ∃ s, Branch R (del R {u}) (del (del R {u}) {x}) S u x s := by
  let D := del R {u}
  let N := del D {x}
  have l : AfterLeaf R D S u := p.after us
  obtain ⟨out,vx⟩ := p.child us he ue xe xu
  change x ∈ verts D at vx
  have cost := (l.av x vx).drop l.h.q.clean
  change τ N + 1 = τ D at cost
  obtain ⟨s,h,bill⟩ := l.h.delete vx
  change State N ((verts D).erase x) s at h
  change s + 3 + deg D x + 9 * τ N = _ at bill
  have d := pos vx
  have vc := Finset.card_erase_add_one vx
  have b : ∀ i ∈ S.erase u, Forced N i := by
    intro i hi
    rintro ⟨T,t,it⟩
    have m := restore (E := D) (x := x) t.1
    have v' : IsTransversal R (insert x T) := by
      obtain ⟨f,_,_,uniq⟩ := LeafProof.unique_edge (p.leaves _ us)
      intro g hg
      by_cases ug : u ∈ g
      · rw [uniq g hg ug,← uniq e he ue]
        exact hit xe (Finset.mem_insert_self ..)
      exact m _ (memD.mpr ⟨hg,ug⟩)
    have := l.cost
    have := Finset.card_insert_le x T
    have := t.2
    exact p.bad i (Finset.mem_erase.mp hi).2 ⟨_,opt v' (by omega),Finset.mem_insert_of_mem it⟩
  have sub : S.erase u ⊆ (verts D).erase x := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun e' => out (e' ▸ (Finset.mem_erase.mp hi).2),
      supp (by rw [l.live i hi]; decide)⟩
  have := Finset.card_erase_add_one us
  have full := h.fullMany (by omega) sub (by omega) b
  have live : ∀ i ∈ S.erase u, deg N i = 1 := by
    intro i hi
    have := degSub (del_subset D {x}) i
    change deg N i ≤ _ at this
    have := l.live i hi
    have := pos (show i ∈ verts N by rw [full]; exact sub hi)
    omega
  have := l.vc
  have := l.gap
  have := l.cost
  have hm := delCount D x
  change deg D x + N.card = D.card at hm
  rw [← full] at h
  rw [← full] at vc
  change ∃ s, Branch R D N S u x s
  exact ⟨s,l,rfl,out,vx,h,by omega,by omega,by omega,by omega,live,b⟩

lemma Field.spread (p : Field R S) (sz : 5 ≤ S.card) (us : u ∈ S) (vs : v ∈ S)
    (ne : u ≠ v) (he : e ∈ R) (ue : u ∈ e) (hf : f ∈ R) (vf : v ∈ f) :
    Disjoint e f := by
  apply Finset.disjoint_left.mpr
  intro i ie jf
  have uf := p.separate vs us ne.symm _ hf vf
  have iu : i ≠ u := fun eq => uf (eq ▸ jf)
  obtain ⟨s,b⟩ := p.branch sz us he ue ie iu
  have m := b.live v (Finset.mem_erase.mpr ⟨ne.symm,vs⟩)
  obtain ⟨g,hg,vg,_⟩ := LeafProof.unique_edge m
  obtain ⟨f',_,_,uniq⟩ := LeafProof.unique_edge (p.leaves v vs)
  have eq := (uniq g ((del_subset R {u}) (b.sub hg)) vg).trans (uniq f hf vf).symm
  exact (memD.mp hg).2 (eq.symm ▸ jf)

lemma Field.count (p : Field R S) (sz : 5 ≤ S.card) (sub : V ⊆ S) :
    ∃ U ⊆ verts R, U.card = 3 * V.card ∧
      ∀ i ∈ U, ∃ j ∈ V, ∃ e ∈ R, j ∈ e ∧ i ∈ e := by
  induction V using Finset.induction_on with
  | empty => exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩
  | @insert i V n ih =>
    obtain ⟨U,h,c',old⟩ := ih ((Finset.subset_insert ..).trans sub)
    have si := sub (Finset.mem_insert_self ..)
    obtain ⟨e,he,ie⟩ := mem_verts.mp (p.sub si)
    have d' : Disjoint e U := by
      apply Finset.disjoint_left.mpr
      intro z ze zu
      obtain ⟨j,jv,f,hf,jf,zf⟩ := old z zu
      have sj := sub (Finset.mem_insert_of_mem jv)
      have ij : i ≠ j := by rintro rfl; contradiction
      exact Finset.disjoint_left.mp (p.spread sz si sj ij he ie hf jf) ze zf
    refine ⟨e ∪ U,Finset.union_subset (subset_verts he) h,?_,?_⟩
    · rw [Finset.card_union_of_disjoint d',p.h.q.l3.card3 _ he,c',Finset.card_insert_of_notMem n]
      omega
    intro z hz
    rcases Finset.mem_union.mp hz with m|m
    · exact ⟨i,Finset.mem_insert_self ..,e,he,ie,m⟩
    obtain ⟨j,jv,u'⟩ := old z m
    exact ⟨j,Finset.mem_insert_of_mem jv,u'⟩

lemma Pattern.largeOrder (p : Pattern R u v a b c d) : 25 ≤ (verts R).card := by
  have count : ({u,v,a,b,c,d} : Pts).card = 6 := by simpa using List.toFinset_card_of_nodup p.distinct
  obtain ⟨U,sub,ct,_⟩ := p.field.count (by omega) (Finset.Subset.refl _)
  have := Finset.card_le_card sub
  have := p.h.eq
  have := p.gap
  omega

