import Bridges
/- The residual census and the number of double assignments.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review
variable {H P C : sys} {I A : Finset ℝ} {x : ℝ} {S U : Finset sys}

noncomputable def others (H : sys) (I : Finset ℝ) (P : sys) :=
  (comps (del H I)).erase P
open scoped Classical in
noncomputable def centres (H : sys) (I : Finset ℝ) (C : sys) :=
  I.filter (fun x => Near H x C)

theorem centres_iff : x ∈ centres H I C ↔ x ∈ I ∧ Near H x C := by
  classical
  exact Finset.mem_filter

theorem sat_of_centre (hc : C ∈ others H I P) (hx : x ∈ centres H I C) :
    C ∈ satellites H I P x :=
  sat_iff.mpr ⟨(Finset.mem_erase.mp hc).1,(Finset.mem_erase.mp hc).2,(centres_iff.mp hx).2⟩

structure Division (H : sys) (I : Finset ℝ) (P : sys) (S U : Finset sys) : Prop where
  eq : others H I P = S ∪ U
  dis : Disjoint S U
  one : ∀ C ∈ S, (verts C).card = 3 ∧ C.card = 1 ∧ tau C = 1
  ten : ∀ C ∈ U, (verts C).card = 10 ∧ C.card = 7 ∧ 2 ≤ (centres H I C).card
  only : ∀ C ∈ U, ∀ x ∈ centres H I C, satellites H I P x = {C}

namespace Stage
variable (d : Stage H I P)
include d

theorem centre_ne (hc : C ∈ others H I P) : (centres H I C).Nonempty := by
  obtain ⟨hne,hc⟩ := Finset.mem_erase.mp hc
  obtain ⟨x,hx,h⟩ := d.other_near hc hne
  exact ⟨x,centres_iff.mpr ⟨hx,(sat_iff.mp h).2.2⟩⟩

theorem two_centres (hc : C ∈ comps (del H I)) (n : (verts C).card = 10) (m : C.card = 7)
    (hx : x ∈ centres H I C) (cross : (crossings H C x).card ≤ 2) :
    2 ≤ (centres H I C).card := by
  by_contra! h
  let G := H \ (C ∪ crossings H C x)
  have hs : G ⊆ H := Finset.sdiff_subset
  have ac := (isClosedIn_of_mem_comps hc).1.trans (del_subset H I)
  have hdis : Disjoint (verts G) (verts C) := by
    apply Finset.disjoint_left.mpr
    intro p hp hpc
    obtain ⟨e,he,hpe⟩ := in_verts_iff.mp hp
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    have hd := Finset.not_disjoint_iff.mpr ⟨p,hpe,hpc⟩
    by_cases heI : Disjoint e I
    · exact hn (Finset.mem_union_left _ ((isClosedIn_of_mem_comps hc).2 e
        (Finset.mem_filter.mpr ⟨he,heI⟩) hd))
    obtain ⟨y,hye,hy⟩ := Finset.not_disjoint_iff.mp heI
    have hy' : y ∈ centres H I C := centres_iff.mpr ⟨hy,e,he,hye,hd⟩
    have eyx := Finset.card_le_one.mp (show (centres H I C).card ≤ 1 by omega) y hy' x hx
    exact hn (Finset.mem_union_right _ (crossings_iff.mpr ⟨he,eyx ▸ hye,hd⟩))
  have hcount := Finset.card_le_card (Finset.union_subset (verts_mono hs) (verts_mono ac))
  rw [Finset.card_union_of_disjoint hdis,d.n,n] at hcount
  have hm : H.card ≤ G.card + (C ∪ crossings H C x).card := by
    have h := Finset.card_sdiff_add_card_inter H (C ∪ crossings H C x)
    have := Finset.card_le_card (show H ∩ (C ∪ crossings H C x) ⊆ C ∪ crossings H C x from
      Finset.inter_subset_right)
    unfold G
    omega
  have := Finset.card_union_le C (crossings H C x)
  have := d.m
  have a := d.a.sub hs
  have := sparse_count a.ha a.hs (Finset.card_pos.mp (by omega))
  omega

theorem divide (sm : SmallInput) (tr : TightThrough 67) (np : (verts P).card ≠ 8) :
    ∃ S U, Division H I P S U := by
  let W := others H I P
  let S := W.filter (fun C => C.card = 1)
  have sb : S ⊆ W := Finset.filter_subset _ _
  have get : ∀ C ∈ W \ S, ∀ x ∈ centres H I C, (verts C).card = 10 ∧ C.card = 7 ∧
      satellites H I P x = {C} ∧ (crossings H C x).card ≤ 2 := by
    intro C hC x hx
    obtain ⟨hc,hn⟩ := Finset.mem_sdiff.mp hC
    exact (d.satellite sm tr np (centres_iff.mp hx).1 (sat_of_centre hc hx)).resolve_left
      (fun h => hn (Finset.mem_filter.mpr ⟨hc,h.2⟩))
  refine ⟨S,W \ S,?_,Finset.disjoint_sdiff,?_,?_,fun C hC x hx => (get C hC x hx).2.2.1⟩
  · rw [Finset.union_comm,Finset.sdiff_union_of_subset sb]
  · intro C hC
    obtain ⟨hc,m⟩ := Finset.mem_filter.mp hC
    obtain ⟨ne,hc⟩ := Finset.mem_erase.mp hc
    have n := vertices_of_one (d.residual.sub (isClosedIn_of_mem_comps hc).1).ha m
    have b := d.tight hc ne
    unfold slack at b
    exact ⟨n,m,by omega⟩
  intro C hC
  have hc := (Finset.mem_sdiff.mp hC).1
  obtain ⟨x,hx⟩ := d.centre_ne hc
  obtain ⟨n,m,_,cross⟩ := get C hC x hx
  exact ⟨n,m,d.two_centres (Finset.mem_erase.mp hc).2 n m hx cross⟩

theorem totals (v : Division H I P S U) :
    (verts P).card + 3*S.card + 10*U.card + I.card = 67 ∧
    P.card + S.card + 7*U.card + 4*I.card = 65 := by
  obtain ⟨hv,hm,_⟩ := deletion d.a.ha d.a.hs d.b.le d.hi
  have hcp : (comps (del H I)).erase P = S ∪ U := v.eq
  have ns := Finset.sum_erase_add (comps (del H I)) (fun C => (verts C).card) d.hp
  have ms := Finset.sum_erase_add (comps (del H I)) Finset.card d.hp
  rw [hcp,Finset.sum_union v.dis,Finset.sum_congr rfl (show ∀ C ∈ S, (verts C).card = 3
    from fun C h => (v.one C h).1),Finset.sum_congr rfl (show ∀ C ∈ U, (verts C).card = 10
    from fun C h => (v.ten C h).1),Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,
    sum_card_verts_comps d.residual.ha.edges_nonempty] at ns
  rw [hcp,Finset.sum_union v.dis,Finset.sum_congr rfl (show ∀ C ∈ S, C.card = 1
    from fun C h => (v.one C h).2.1),Finset.sum_congr rfl (show ∀ C ∈ U, C.card = 7
    from fun C h => (v.ten C h).2.1),Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,
    sum_card_comps d.residual.ha.edges_nonempty] at ms
  rw [d.n] at hv
  rw [d.m] at hm
  omega

theorem allocate (v : Division H I P S U) :
    ∃ A ⊆ I, S.card + 2*U.card ≤ I.card + A.card ∧
      (∀ x ∈ A, (satellites H I P x).card = 2 ∧ satellites H I P x ⊆ S) ∧
      (↑A : Set ℝ).PairwiseDisjoint (satellites H I P) := by
  classical
  have get : ∀ C ∈ S, ∃ x ∈ I, C ∈ satellites H I P x := by
    intro C hc
    have h : C ∈ others H I P := by rw [v.eq]; exact Finset.mem_union_left _ hc
    obtain ⟨ne,hc⟩ := Finset.mem_erase.mp h
    exact d.other_near hc ne
  choose! f hf hf' using get
  let T := U.biUnion (centres H I)
  have dis : (↑U : Set sys).PairwiseDisjoint (centres H I) := by
    intro C hC B hB ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have := (v.only _ hC x hx).symm.trans (v.only _ hB x hy)
    exact ne (Finset.singleton_inj.mp this)
  have sub : T ⊆ I := by
    intro x hx
    obtain ⟨_,_,hx⟩ := Finset.mem_biUnion.mp hx
    exact (centres_iff.mp hx).1
  have lo : 2*U.card ≤ T.card := by
    have h : (∑ _ ∈ U, (2:ℕ)) ≤ ∑ C ∈ U, (centres H I C).card :=
      Finset.sum_le_sum fun _ h => (v.ten _ h).2.2
    unfold T
    rw [Finset.card_biUnion dis]
    rw [Finset.sum_const,smul_eq_mul,mul_comm] at h
    exact h
  have inc : ∀ x, S.filter (fun C => f C = x) ⊆ satellites H I P x := by
    intro x C hc
    obtain ⟨hcS,rfl⟩ := Finset.mem_filter.mp hc
    exact hf' C hcS
  have zero : ∀ x ∈ T, assigned S f x = 0 := by
    intro x hx
    obtain ⟨C,hC,hx⟩ := Finset.mem_biUnion.mp hx
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro B hB
    have := inc x hB
    rw [v.only _ hC x hx,Finset.mem_singleton] at this
    exact Finset.disjoint_left.mp v.dis (Finset.mem_filter.mp hB).1 (this.symm ▸ hC)
  have two : ∀ x ∈ I, assigned S f x ≤ 2 :=
    fun x hx => (Finset.card_le_card (inc x)).trans (d.two_bound hx)
  have cnt := count_assignments I T S f (fun C hc => hf C hc) sub zero two
  let A := I.filter (fun x => assigned S f x = 2)
  have exactsat : ∀ x ∈ A, satellites H I P x = S.filter (fun C => f C = x) := by
    intro x hx
    obtain ⟨hx,eq⟩ := Finset.mem_filter.mp hx
    exact (Finset.eq_of_subset_of_card_le (inc x) ((d.two_bound hx).trans eq.ge)).symm
  refine ⟨A,Finset.filter_subset _ _,?_,?_,?_⟩
  · change S.card + T.card ≤ I.card + A.card at cnt
    omega
  · intro x hx
    rw [exactsat x hx]
    exact ⟨(Finset.mem_filter.mp hx).2,Finset.filter_subset _ _⟩
  intro x hx y hy ne
  apply Finset.disjoint_left.mpr
  intro C hC hC'
  rw [exactsat _ hx] at hC
  rw [exactsat _ hy] at hC'
  exact ne ((Finset.mem_filter.mp hC).2.symm.trans (Finset.mem_filter.mp hC').2)
end Stage
#print axioms Stage.divide
#print axioms Stage.totals
#print axioms Stage.allocate
end PA757.Review
