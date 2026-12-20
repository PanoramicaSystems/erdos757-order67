import ReductionProof
import OPL.Liu757.Ribbon

/-! Vertex cuts in the graph whose adjacent pairs are those lying
in an original triple. No change to the definition of Separator. -/
namespace Descent.Shadow
open Liu757 OpenProblemsLab.HY Forward

def Sides (E : Fam) (V X Y : Pts) : Prop :=
  X ⊆ V ∧ Y ⊆ V ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧
  ∀ e ∈ E, Disjoint e X ∨ Disjoint e Y

variable {E : Fam} {V X Y : Pts}
set_option linter.concreteInstances false
variable [laws : Laws]
include laws

lemma minimumTwo (h : State E (verts E) 0) {i : ℕ} (hi : i ∈ verts E) : 2 ≤ deg E i := by
  have := Forward.pos hi
  have := h.notLeaf i
  omega

lemma partition (h : State E (verts E) 0) (j : Joined E)
    (s : Sides E (verts E) X Y) :
    ∃ A B : Fam, E = A ∪ B ∧ Disjoint A B ∧ 2 ≤ A.card ∧ 2 ≤ B.card ∧
      3 ≤ (verts A ∩ verts B).card ∧ verts A ∩ verts B ⊆ verts E \ (X ∪ Y) := by
  obtain ⟨sx,sy,⟨x,hx⟩,⟨y,hy⟩,_,sep⟩ := s
  let A := del E Y
  let B := E \ A
  have sub : A ⊆ E := del_subset ..
  have d : Disjoint A B := Finset.disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp b).2 a
  have off : Disjoint (verts B) X := by
    apply Finset.disjoint_left.mpr
    intro u hu ux
    obtain ⟨e,he,ue⟩ := mem_verts.mp hu
    obtain ⟨he,na⟩ := Finset.mem_sdiff.mp he
    exact na (mem_del.mpr ⟨he,(sep e he).resolve_left fun t => Finset.disjoint_left.mp t ue ux⟩)
  have ax : Inc E {x} ⊆ A := by
    intro e he
    obtain ⟨he,xe⟩ := inc1.mp he
    exact mem_del.mpr ⟨he,(sep e he).resolve_left fun t => Finset.disjoint_left.mp t xe hx⟩
  have by' : Inc E {y} ⊆ B := by
    intro e he
    obtain ⟨he,ye⟩ := inc1.mp he
    exact Finset.mem_sdiff.mpr ⟨he,fun a => Finset.disjoint_left.mp (mem_del.mp a).2 ye hy⟩
  have ca : 2 ≤ A.card := (minimumTwo h (sx hx)).trans
    ((incDeg E x).symm.le.trans (Finset.card_le_card ax))
  have cb : 2 ≤ B.card := (minimumTwo h (sy hy)).trans
    ((incDeg E y).symm.le.trans (Finset.card_le_card by'))
  have c : verts A ∩ verts B ⊆ verts E \ (X ∪ Y) := by
    intro u hu
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_sdiff.mpr ⟨verts_mono sub a,fun m => (Finset.mem_union.mp m).elim
      (Finset.disjoint_left.mp off b) (Finset.disjoint_left.mp (verts_del_disjoint E Y) a)⟩
  have lo : 3 ≤ (verts A ∩ verts B).card := by
    by_contra! small
    exact h.noCut j sub (Finset.card_pos.mp (by omega))
      (Finset.card_pos.mp (show 0 < B.card by omega)) ((show (verts A ∩ verts B).card ≤ 2 by omega))
  exact ⟨A,B,(Finset.union_sdiff_of_subset sub).symm,d,ca,cb,lo,c⟩

lemma atLeast (h : State E (verts E) 0) (j : Joined E) (big : 14 < (verts E).card)
    (s : Sides E (verts E) X Y) : 4 ≤ (verts E \ (X ∪ Y)).card := by
  obtain ⟨A,B,e,d,ca,cb,lo,c⟩ := partition h j s
  have := Finset.card_le_card c
  by_contra! n
  apply conditional_exclusion Laws.bound Laws.four reduction E
  exact ⟨h.q,j,big,by have := h.eq; omega,A,B,e,d,ca,cb,by omega⟩

lemma upper (h : State E (verts E) 0) (j : Joined E) (ne : E.Nonempty) :
    ∃ X Y, Sides E (verts E) X Y ∧ (verts E \ (X ∪ Y)).card ≤ 4 := by
  have gap := h.gapTight j ne
  have big : 5 < (verts E).card := by
    have lo : (verts E).card * 2 ≤ ∑ x ∈ verts E, deg E x := by
      rw [← Finset.sum_const_nat (s := verts E) (f := fun _ => 2) (m := 2) (by intros; rfl)]
      exact Finset.sum_le_sum fun _ h' => minimumTwo h h'
    rw [l3_weight h.q.l3] at lo
    omega
  obtain ⟨x,hx,d⟩ : ∃ x ∈ verts E, deg E x = 2 := by
    by_contra! no
    have lo : (verts E).card * 3 ≤ ∑ x ∈ verts E, deg E x := by
      rw [← Finset.sum_const_nat (s := verts E) (f := fun _ => 3) (m := 3) (by intros; rfl)]
      exact Finset.sum_le_sum fun i hi => by have := minimumTwo h hi; have := no i hi; omega
    rw [l3_weight h.q.l3] at lo
    omega
  obtain ⟨P,Q,p⟩ := duo h.q d
  let Y := verts E \ insert x (P ∪ Q)
  have c := Finset.card_union_le P Q
  have := p.size
  have := p.swap.size
  have yn : Y.Nonempty := by
    have := Finset.card_insert_le x (P ∪ Q)
    have := Finset.le_card_sdiff (insert x (P ∪ Q)) (verts E)
    exact Finset.card_pos.mp (by unfold Y; omega)
  have s : Sides E (verts E) {x} Y := by
    refine ⟨Finset.singleton_subset_iff.mpr hx,Finset.sdiff_subset,Finset.singleton_nonempty _,
      yn,Finset.disjoint_singleton_left.mpr (by simp [Y]),?_⟩
    intro e he
    by_cases xe : x ∈ e
    · right
      apply Finset.disjoint_left.mpr
      intro i ie iy
      apply (Finset.mem_sdiff.mp iy).2
      rcases p.casesOnEdge he xe with rfl|rfl
      all_goals simp only [Finset.mem_insert,Finset.mem_union] at ie ⊢; tauto
    exact Or.inl (by simp [xe])
  have sub : verts E \ ({x} ∪ Y) ⊆ P ∪ Q := by
    intro i hi
    obtain ⟨iv,m⟩ := Finset.mem_sdiff.mp hi
    by_contra n
    have ix : i ≠ x := fun eq => m (Finset.mem_union_left _ (Finset.mem_singleton.mpr eq))
    exact m (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨iv,by simp [ix,n]⟩))
  exact ⟨_,_,s,by have := Finset.card_le_card sub; omega⟩

lemma attained (h : State E (verts E) 0) (j : Joined E) (big : 14 < (verts E).card) :
    ∃ X Y, Sides E (verts E) X Y ∧ (verts E \ (X ∪ Y)).card = 4 := by
  have ne : E.Nonempty := by
    by_contra f
    rw [Finset.not_nonempty_iff_eq_empty.mp f] at big
    simp [verts] at big
  obtain ⟨X,Y,s,u⟩ := upper h j ne
  exact ⟨_,_,s,le_antisymm u (atLeast h j big s)⟩

lemma cutBound (q : InQ E) (sub : verts E ⊆ V) (big : 14 < V.card)
    (s : Sides E V X Y) (small : (V \ (X ∪ Y)).card ≤ 3) :
    9 * τ E + 3 ≤ 4 * V.card := by
  by_contra! fail
  have v := Finset.card_le_card sub
  have u := Laws.bound q
  rcases E.eq_empty_or_nonempty with e|n
  · rw [e,tau_empty] at fail
    omega
  have := q.gap E (Finset.Subset.refl _) n
  have full := Finset.eq_of_subset_of_card_le sub (by omega)
  subst V
  have h : State E (verts E) 0 := ⟨q,Finset.Subset.refl _,by omega⟩
  have := atLeast h (joinedSmall q (by omega)) big s
  omega

end Descent.Shadow
