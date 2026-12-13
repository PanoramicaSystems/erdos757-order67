import Residual
/- The corrected five-mark lemma, including the exception rather than
   assuming a prescription up to 172. Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F D W C : sys} {b : ℝ → ℕ} {e f : link} {x y : ℝ} {M j : ℕ}

theorem cap_one {N : Finset sys} (eq : (∑ C ∈ N, capacity b C) ≤ N.card)
    (h : C ∈ N) : BadPair C b := by
  have rest : (N.erase C).card ≤ ∑ K ∈ N.erase C, capacity b K := by
    simpa using (Finset.sum_le_sum (s:=N.erase C) (f:=fun _ => 1) (g:=capacity b)
      (fun K _ => (cap_range b K).1))
  have := Finset.sum_erase_add N (capacity b) h
  have := Finset.card_erase_add_one h
  have := cap_range b C
  exact cap_bad.mp (by omega)

theorem Pieces.sum_val (p : Pieces F b) :
    (∑ C ∈ comps F, val C) + 45*((weight F b : ℤ)-2*(comps F).card) ≤ cost F b := by
  have h := sum_cost p.a.inA b
  simp_rw [cost_eq _ b] at h
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,← Nat.cast_sum,
    sum_weight_comps p.a.inA,Finset.sum_const,nsmul_eq_mul] at h
  rw [cost_eq]
  omega

theorem deduct_other {N : Finset sys} {v : ℤ} (lo : ∀ C ∈ N, v ≤ val C) (hc : C ∈ N) :
    val C + ((N.card:ℤ)-1)*v ≤ ∑ K ∈ N, val K := by
  have h := Finset.sum_le_sum (s:=N.erase C) (f:=fun _ => v) (g:=val)
    (fun K hK => lo _ (Finset.mem_erase.mp hK).2)
  rw [Finset.sum_const,nsmul_eq_mul] at h
  have := Finset.sum_erase_add N val hc
  have eq : (N.card : ℤ)-1 = (N.erase C).card := by have := Finset.card_erase_add_one hc; omega
  rw [eq]
  omega

theorem small_failure (a : InA H) (sp : Splits H b F) (c : Connected H)
    (hj : (H \ F).Nonempty) (m : UsesMarks H b D) (hw : 5 ≤ weight H b)
    (sub : W ⊆ D ∪ (H \ F)) (r : Failure F (remark H F b) W)
    (l : Light M j) (hm : H.card + 2 ≤ M) (hn : H.card + 2 < j)
    (hc : cost F (remark H F b) ≤ 172) : 4 ≤ W.card := by
  have := r.one
  have := r.paid
  have := r.price
  have := (r.pcs.short_cost r.short).1
  have := r.lt
  have := r.two
  have hd := (demand_size a r.pairs sub).1
  have hl : size W + (touched F W).card ≤ marks F W (remark H F b) ∨
      2 * W.card ≤ size W := by
    by_cases h : (W ∩ (H \ F)).card = 0
    · exact Or.inl (extra_joins sp c hj m sub (Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.card_eq_zero.mp h)))
    exact Or.inr (by omega)
  by_cases h : W.card = 2
  · have := r.dear l (by intro C h; have := sp.component_card_le h; omega)
      (by intro C h; have := sp.component_card_le h; omega) h
    omega
  by_contra! h'
  have := covers_all a sp c hj m sub (Finset.card_pos.mp (by omega)) (by omega)
  have := hj.card_pos
  omega

structure ThreeWay (H : sys) (b : ℝ → ℕ) (F : sys) : Prop where
  split : Splits H b F
  join : (H \ F).card = 1
  three : (comps F).card = 3
  pcs : Pieces F (remark H F b)
  bad : ∀ C ∈ comps F, BadPair C (remark H F b)
  total : 165 ≤ cost H b
  limit : ∀ C ∈ comps F, val C ≤ 32

theorem Light.five (l : Light M j) (he : Prior M) (a : Allowed H) (s : Sufficient H b)
    (lm : LowMarks H b) (m : UsesMarks H b D) (pl : PairList D) (fp : FreePairs H D)
    (sm : ∀ e ∈ D, e.card ≤ 2) (hm : H.card + 2 < M) (hn : H.card + 2 < j)
    (c : Connected H) (cut : ¬ CutFree H) (hw : 5 ≤ weight H b) (hd : D.card ≤ 3)
    (cost0 : cost H b ≤ 172) (bad : ¬ CanMeet H D) : ∃ F, ThreeWay H b F := by
  obtain ⟨F,sp⟩ := he.splits a s (by omega) (by omega)
  have p := split_pieces he l a sp (by omega) (fun _ => by omega) (by omega) (by omega)
  obtain ⟨W,sub,r⟩ := split_failure a sp p lm m pl fp sm bad
  have hj := sp.joins_nonempty a.inA c cut
  have := cost_split a.inA sp
  have hf := small_failure a.inA sp c hj m hw sub r l (by omega) hn (by omega)
  have hs := (demand_size a.inA r.pairs sub).2
  have := r.price
  have := r.paid
  have := r.lt
  have := (r.pcs.short_cost r.short).1
  have eq : marks F W (remark H F b) = 8 := by omega
  have pos : (touched F W).Nonempty := Finset.card_pos.mp r.one
  have ht := (covers_joins sp c hj m sub pos (by omega)).2
  have hx := covers_all a.inA sp c hj m sub pos (by omega)
  have := hj.card_pos
  have h3 : (comps F).card = 3 := by rw [← ht]; omega
  have allbad : ∀ C ∈ comps F, BadPair C (remark H F b) := by
    have cap := r.short
    rw [Short,ht] at cap
    intro C hc
    have h4 : W.card = (comps F).card + 1 := by omega
    rw [h4] at cap
    exact cap_one (Nat.le_of_lt_succ cap) hc
  refine ⟨F,sp,by omega,h3,p,allbad,by omega,?_⟩
  intro C hc
  have hh := deduct_other (fun C h => p.pay _ h (allbad _ h)) hc
  rw [h3] at hh
  have hv := p.sum_val
  have hv := (add_le_add_left hh _).trans hv
  rw [sp.weight_eq a.inA,h3] at hv
  omega

#print axioms Light.five
end PA757.Review.Psi
