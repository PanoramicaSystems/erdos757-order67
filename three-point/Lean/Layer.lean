import Endpoints

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}

variable {S : Pts}
structure Field (E : Fam) (S : Pts) : Prop where
  h : State E (verts E) 8
  gap : (verts E).card = E.card + 2
  big : 5 < (verts E).card
  size : 4 ≤ S.card
  leaves : ∀ i ∈ S, deg E i = 1
  bad : ∀ i ∈ S, Forced E i

lemma Field.sub (p : Field E S) : S ⊆ verts E :=
  fun i hi => supp (by rw [p.leaves i hi]; decide)

lemma Field.separate (p : Field E S) (u' : u ∈ S) (x' : x ∈ S) (ne : u ≠ x) :
    Apart E u x :=
  leaves_separate p.h.q p.gap (by have := p.big; omega) (p.leaves _ u') (p.leaves _ x') ne

variable [laws : Laws]
include laws

lemma Pattern.field (p : Pattern R u v a b c d) : Field R {u,v,a,b,c,d} := by
  have c' : ({u,v,a,b,c,d} : Pts).card = 6 := by simpa using List.toFinset_card_of_nodup p.distinct
  exact ⟨p.h,p.gap,by have := p.size; omega,by omega,p.leaves,p.forced⟩

lemma State.fullMany (p : State E V s) (small : s ≤ 9) (sub : S ⊆ V)
    (sz : 4 ≤ S.card) (bad : ∀ i ∈ S, Forced E i) : verts E = V := by
  by_contra ne
  obtain ⟨i,hi,io⟩ := Finset.not_subset.mp (show ¬ V ⊆ verts E from
    fun u' => ne (Finset.Subset.antisymm p.sub u'))
  obtain ⟨sub',ct⟩ := p.removeIso hi io
  obtain ⟨m,h⟩ := state p.q sub'
  have := Finset.pred_card_le_card_erase (s := S) (a := i)
  obtain ⟨j,hj,k,hk,l,hl,jk,jl,kl⟩ :=
    Finset.two_lt_card.mp (show 2 < (S.erase i).card by omega)
  have a' := Finset.erase_subset i S
  have b' := Finset.erase_subset_erase i sub
  have := h.three (b' hj) (b' hk) (b' hl) jk jl kl (bad _ (a' hj)) (bad _ (a' hk)) (bad _ (a' hl))
  have := h.eq
  have := p.eq
  omega

lemma State.fourAvail (p : State E (verts E) 4) (u' : deg E u = 1)
    (v' : deg E v = 1) (ne : u ≠ v) (hx : x ∈ verts E) : Available E x := by
  by_contra f'
  obtain ⟨m,h,eq⟩ := p.delete hx
  have := pos hx
  have := noSave p.q f'
  obtain rfl : m = 0 := by omega
  have live (i : ℕ) (hi : deg E i = 1) : i = x := by
    by_contra n
    have hv : i ∈ verts (del E {x}) := by
      rw [h.full (by decide)]
      exact Finset.mem_erase.mpr ⟨n,supp (by omega)⟩
    have := pos hv
    have := degSub (del_subset E {x}) i
    exact h.notLeaf i (by omega)
  exact ne ((live _ u').trans (live _ v').symm)

structure AfterLeaf (E D : Fam) (S : Pts) (u : ℕ) : Prop where
  field : Field E S
  mem : u ∈ S
  eq : D = del E {u}
  h : State D (verts D) 4
  gap : (verts D).card = D.card + 2
  vc : (verts D).card + 1 = (verts E).card
  cost : τ D = τ E
  live : ∀ i ∈ S.erase u, deg D i = 1
  av : ∀ i ∈ verts D, Available D i

lemma Field.after (p : Field E S) (u' : u ∈ S) : AfterLeaf E (del E {u}) S u := by
  have big := p.big
  have du := p.leaves _ u'
  obtain ⟨v',vc,gap⟩ := peelOne p.h.q p.gap (by omega) du
  have cost := noSave p.h.q (p.bad _ u')
  obtain ⟨m,h,eq⟩ := p.h.delete (p.sub u')
  obtain rfl : m = 4 := by omega
  rw [← v'] at h
  have live : ∀ i ∈ S.erase u, deg (del E {u}) i = 1 := by
    intro i hi
    obtain ⟨iu,si⟩ := Finset.mem_erase.mp hi
    obtain ⟨a',b',l⟩ := bud p.h.q (p.leaves i si)
    exact (l.survive p.h.q p.gap (by omega) du iu).deg1
  have := Finset.card_erase_add_one u'
  have := p.size
  obtain ⟨i,hi,j,hj,_,_,ij,_,_⟩ :=
    Finset.two_lt_card.mp (show 2 < (S.erase u).card by omega)
  exact ⟨p,u',rfl,h,gap,vc,cost,live,fun _ hx => h.fourAvail (live i hi) (live j hj) ij hx⟩

omit laws in
lemma Field.child (p : Field E S) (u' : u ∈ S) (he : e ∈ E) (ue : u ∈ e)
    (xe : x ∈ e) (xu : x ≠ u) : x ∉ S ∧ x ∈ verts (del E {u}) := by
  have := p.big
  have v' := (peelOne p.h.q p.gap (by omega) (p.leaves _ u')).1
  exact ⟨fun h => p.separate u' h xu.symm _ he ue xe,by rw [v']; exact Finset.mem_erase.mpr ⟨xu,subset_verts he xe⟩⟩

lemma Field.nonadjacent (p : Field E S) (u' : u ∈ S) 
    (fx : Forced E x) (xu : x ≠ u) : Apart E u x := by
  intro e he ue xe
  have a' := p.after u'
  obtain ⟨T,t,tx⟩ := a'.av x (p.child u' he ue xe xu).2
  apply fx
  refine ⟨T,⟨?_,t.2.trans a'.cost⟩,tx⟩
  obtain ⟨f,_,_,uniq⟩ := LeafProof.unique_edge (p.leaves _ u')
  intro g hg
  by_cases ug : u ∈ g
  · rw [uniq g hg ug,← uniq e he ue]
    exact hit xe tx
  exact t.1 _ (memD.mpr ⟨hg,ug⟩)

