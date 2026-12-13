import Shifted
/- A deficient subfamily after a replacement. The demand X and the
   singleton q are forced. A separate unused mark j lies in q's piece.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H F D W C : sys} {e X : link} {i j p q x y : ℝ} {b : ℝ → ℕ} {M N : ℕ}

structure Fixed (H F : sys) (b : ℝ → ℕ) (X : link) (p q j : ℝ) (W : sys) : Prop where
  a : InA H
  c : Connected H
  cut : ¬ CutFree H
  sp : Splits H b F
  g : Pieces F (remark H F b)
  bill : cost H b ≤ 172
  low : X.card = 1 → cost H b ≤ 72
  weight : PA757.weight H b = X.card + 3
  x1 : 1 ≤ X.card
  x2 : X.card ≤ 2
  xq : q ∉ X
  xj : j ∉ X
  pj : p ≠ j
  qj : q ≠ j
  u : UsesMarks H b (insert {j} (insert X (singles p q)))
  ww : W ⊆ insert X (singles p q) ∪ (H \ F)
  xin : X ∈ W
  qin : {q} ∈ W
  short : Short F W (capacity (remark H F b))
  bad : ¬ Works F W
  same : touched F (insert {j} W) = touched F W

theorem family_size (a : InA H) (hw : W ⊆ insert X (singles p q) ∪ (H \ F))
    (hx : X ∈ W) (h2 : X.card ≤ 2) :
    W.card + X.card + 2*(W ∩ (H \ F)).card ≤ size W + 1 ∧
      W.card ≤ (W ∩ (H \ F)).card + 3 := by
  have sub : W.erase X ⊆ singles p q ∪ (H \ F) := by
    intro e he
    obtain ⟨he,h⟩ := Finset.mem_erase.mp he
    rcases Finset.mem_union.mp (hw h) with v|v
    · exact Finset.mem_union_left _ ((Finset.mem_insert.mp v).resolve_left he)
    exact Finset.mem_union_right _ v
  obtain ⟨hs,hc⟩ := singles_shape a sub
  have no : X ∉ H \ F := fun h => by have := a.1.card3 _ (Finset.mem_sdiff.mp h).1; omega
  have eq : W.erase X ∩ (H \ F) = W ∩ (H \ F) := by
    ext e
    simp only [Finset.mem_inter,Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun he => no (he ▸ h.2),h.1⟩,h.2⟩⟩
  rw [eq] at hs hc
  have := Finset.card_erase_add_one hx
  have hh : size (W.erase X) + X.card = size W := Finset.sum_erase_add W Finset.card hx
  omega

namespace Fixed
variable (r : Fixed H F b X p q j W)
include r

theorem no_j : ({j}:link) ∉ W := by
  intro hj
  rcases Finset.mem_union.mp (r.ww hj) with h|h
  · simp only [singles,Finset.mem_insert,Finset.mem_singleton,Finset.singleton_inj] at h
    rcases h with h|h|h
    · exact r.xj (by rw [← h]; simp)
    · exact r.pj h.symm
    exact r.qj h.symm
  have := r.a.1.card3 _ (Finset.mem_sdiff.mp h).1
  simp at this

theorem sub' : insert {j} W ⊆ insert {j} (insert X (singles p q)) ∪ (H \ F) := by
  intro e he
  rcases Finset.mem_insert.mp he with rfl|he
  · simp
  rcases Finset.mem_union.mp (r.ww he) with h|h
  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
  exact Finset.mem_union_right _ h

theorem size' : size (insert {j} W) = size W + 1 := by
  rw [size,size,Finset.sum_insert r.no_j,Finset.card_singleton,Nat.add_comm]

theorem budget :
    W.card + X.card + 2*(W ∩ (H \ F)).card ≤ size (insert {j} W) ∧
    size (insert {j} W) ≤ marks F W (remark H F b) ∧
    W.card ≤ (W ∩ (H \ F)).card + 3 ∧
    ((W ∩ (H \ F)).card = 0 →
      size (insert {j} W) + (touched F W).card ≤ marks F W (remark H F b)) := by
  have hh := family_size r.a r.ww r.xin r.x2
  have ht : size (insert {j} W) ≤ marks F (insert {j} W) (remark H F b) :=
    ((r.u.add_joins r.sp).mono r.sub').size_le
  rw [marks,r.same] at ht
  refine ⟨by rw [r.size']; omega,ht,hh.2,?_⟩
  intro h
  have dis : Disjoint (insert ({j}:link) W) (H \ F) := by
    refine Finset.disjoint_insert_left.mpr ⟨?_,Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp h)⟩
    intro h
    have := r.a.1.card3 _ (Finset.mem_sdiff.mp h).1
    simp at this
  have := extra_joins r.sp r.c (r.sp.joins_nonempty r.a r.c r.cut) r.u r.sub' dis
  rwa [marks,r.same] at this

theorem count :
    (W.card = 2 ∧ X.card = 2 ∧ (touched F W).card = 1 ∧
      5 ≤ marks F W (remark H F b) ∧ 160 ≤ cost H b) ∨
    (W.card = 4 ∧ X.card = 2 ∧ (touched F W).card = 3 ∧
      marks F W (remark H F b) = 8 ∧ marks F W (remark H F b) ≤ size (insert {j} W)
      ∧ 165 ≤ cost H b) := by
  have ne : X ≠ {q} := fun h => r.xq (by rw [h]; simp)
  have := Finset.one_lt_card.mpr ⟨X,r.xin,{q},r.qin,ne⟩
  have lt := (cap_total F W _).trans_lt r.short
  have := cost_split r.a r.sp
  have := r.bill
  have := r.low
  have := r.x1
  have := r.x2
  have ⟨h1,h2⟩ := r.g.short_cost r.short
  obtain ⟨b1,b2,b3,b4⟩ := r.budget
  have tw : W.card = 2 → (W ∩ (H \ F)).card = 0 := by
    intro hh
    by_contra! hz
    obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (W ∩ (H \ F)).card by omega)
    obtain ⟨hw,hj⟩ := Finset.mem_inter.mp he
    have := join_two r.a r.sp hj hw
    omega
  have one : 1 ≤ (touched F W).card := by
    have on := ((r.u.add_joins r.sp).mono r.sub').onVerts
    have hq : q ∈ verts F := on (mem_verts_of_mem
      (Finset.mem_insert_of_mem r.qin) (Finset.mem_singleton_self q))
    exact Finset.card_pos.mpr ⟨compOf F q,met_from_touch r.qin
      (meeting_of_mem (mem_comps.mpr ⟨q,hq,rfl⟩) (Finset.mem_singleton_self q) (mem_verts_compOf hq))⟩
  omega

theorem large (h : W.card ≠ 2) : ThreeWay H b F := by
  obtain ⟨h4,x2,h3,m8,eq,h165⟩ := r.count.resolve_left (fun v => h v.1)
  have pos : (touched F (insert {j} W)).Nonempty := Finset.card_pos.mp (by rw [r.same,h3]; decide)
  have hj := r.sp.joins_nonempty r.a r.c r.cut
  have heq : marks F (insert {j} W) (remark H F b) ≤ size (insert {j} W) := by
    rw [marks,r.same]
    exact eq
  have ht := (covers_joins r.sp r.c hj r.u r.sub' pos heq).2
  have hx := covers_all r.a r.sp r.c hj r.u r.sub' pos heq
  rw [r.same] at ht
  rw [marks,r.same] at hx
  change marks F W (remark H F b) = _ at hx
  have := r.weight
  have h3' : (comps F).card = 3 := ht ▸ h3
  have h1 : (H \ F).card = 1 := by omega
  have allbad : ∀ C ∈ comps F, BadPair C (remark H F b) := by
    have cap := r.short
    rw [Short,ht,h4,show 4 = (comps F).card + 1 by omega] at cap
    exact fun C hc => cap_one (Nat.le_of_lt_succ cap) hc
  refine ⟨r.sp,h1,h3',r.g,allbad,h165,?_⟩
  intro C hc
  have hv := r.g.deduct (by omega) r.short (show C ∈ touched F W from ht.symm ▸ hc)
  have := (cost_split r.a r.sp).trans r.bill
  omega

theorem small (h : W.card = 2) :
    X.card = 2 ∧ 160 ≤ cost H b ∧ ∃ C ∈ comps F, X ⊆ verts C ∧ q ∈ verts C ∧
      val C ≤ 37 ∧ ∀ x ∈ X, Incomp C q x := by
  obtain ⟨_,x2,h1,h5,h160⟩ := r.count.resolve_right (fun v => by omega)
  obtain ⟨C,ht⟩ := Finset.card_eq_one.mp h1
  have hc := touch_sub (show C ∈ touched F W by simp [ht])
  have u := ((r.u.add_joins r.sp).mono r.sub').mono (Finset.subset_insert _ W)
  have hv := verts_subset_meetingFamily u.onVerts
  change verts W ⊆ (touched F W).biUnion verts at hv
  rw [ht,Finset.singleton_biUnion] at hv
  have sub := (edge_subset_verts r.xin).trans hv
  have qv := hv (mem_verts_of_mem r.qin (Finset.mem_singleton_self q))
  have hcost := (r.g.budget hc).trans ((cost_split r.a r.sp).trans r.bill)
  rw [cost_eq] at hcost
  rw [marks,ht,Finset.sum_singleton] at h5
  refine ⟨x2,h160,C,hc,sub,qv,by omega,?_⟩
  intro x hx
  by_contra hh
  have sb := Finset.insert_subset_iff.mpr ⟨r.qin,Finset.singleton_subset_iff.mpr r.xin⟩
  have ne : ({q}:link) ≠ X := fun e => r.xq (by rw [← e]; simp)
  have eq := Finset.eq_of_subset_of_card_le sb (by rw [h,Finset.card_pair ne])
  apply r.bad
  have hm := pair_meet (Finset.mem_singleton_self q) hx hh
  rw [eq] at hm
  apply Works.single r.g.a.inA _ hm
  intro e he
  rw [← eq] at he
  rcases Finset.mem_insert.mp he with h|h
  · rw [h]
    exact meeting_of_mem hc (Finset.mem_singleton_self q) qv
  rw [Finset.mem_singleton.mp h]
  exact meeting_of_mem hc hx (sub hx)

end Fixed
#print axioms Fixed.count
#print axioms Fixed.large
end PA757.Review.Psi
