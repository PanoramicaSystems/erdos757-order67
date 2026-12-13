import CubicView
/- At most two pieces after removing a cubic point. Three force Hall capacity.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem sum_lower {S : Finset sys} (f : sys → ℤ) {v : ℤ} (p : ∀ C ∈ S, v ≤ f C) :
    (S.card:ℤ) * v ≤ ∑ C ∈ S, f C := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=S) p

theorem one_lower {S : Finset sys} (f : sys → ℤ) {v : ℤ} (p : ∀ C ∈ S, v ≤ f C)
    (hc : C ∈ S) : f C + ((S.card:ℤ)-1) * v ≤ ∑ C ∈ S, f C := by
  have h := sum_lower (S:=S.erase C) f (fun K hk => p K (Finset.mem_erase.mp hk).2)
  have := Finset.sum_erase_add S f hc
  rw [show (S.card:ℤ)-1 = (S.erase C).card by have := Finset.card_erase_add_one hc;omega]
  omega

namespace View
variable (r : View H K F D M x b)
include r

theorem strict_piece (hc : C ∈ comps F) : C ⊂ H :=
  Finset.ssubset_of_subset_of_ssubset (isClosedIn_of_mem_comps hc).1 r.sub

theorem c3 (hc : C ∈ comps F) : 3 ≤ weight C b :=
  (r.mi.piece hc).three r.base (r.strict_piece hc) (nonempty_of_mem_comps hc)

theorem c52 (hc : C ∈ comps F) (w : weight C b ≤ 3) : 52 ≤ val C :=
  ((r.mi.piece hc).at_three r.base (r.strict_piece hc) (nonempty_of_mem_comps hc) w).2

theorem c90 (hc : C ∈ comps F) : 90 ≤ cost C b := by
  have := r.c3 hc
  have := r.c52 hc
  have := r.pcs.pos C hc
  rw [cost_eq]
  omega

theorem sum : ∑ C ∈ comps F, cost C b ≤ 287 :=
  (sum_cost r.pcs.a.inA b).trans r.cap

theorem cap3 : (comps F).card ≤ 3 := by
  have := (sum_lower (S:=comps F) (fun C => cost C b) (fun _ h => r.c90 h)).trans r.sum
  omega

theorem single_price (hc : C ∈ comps F) :
    cost C b + (((comps F).card:ℤ)-1)*90 ≤ 287 :=
  (one_lower (S:=comps F) (fun C => cost C b) (fun _ h => r.c90 h) hc).trans r.sum

theorem not3 (n : (comps F).card = 3) : False := by
  have up : ∀ C ∈ comps F, weight C b ≤ 4 := by
    intro C hc
    have h := r.single_price hc
    rw [cost_eq] at h
    have := r.pcs.pos C hc
    omega
  have big : 12 ≤ weight F b := by
    have w := r.weight_eq
    have l := r.mi.sum r.base r.sub
    by_contra! no
    have high : ∀ C ∈ comps F, 97 ≤ cost C b := by
      intro C hc
      have p := one_lower (S:=comps F) (fun C => (weight C b:ℤ)) (v:=3)
        (fun _ h => by have := r.c3 h;omega) hc
      rw [← Nat.cast_sum,sum_weight_comps r.pcs.a.inA] at p
      have := r.c52 hc (by omega)
      have := r.c3 hc
      rw [cost_eq]
      omega
    have := (sum_lower (S:=comps F) (fun C => cost C b) high).trans r.sum
    omega
  have cap2 : ∀ C ∈ comps F, capacity b C = 2 := by
    intro C hc
    have := (add_le_add_left (deduct_other r.pcs.pos hc) _).trans r.pcs.sum_val
    have := r.cap
    have := cap_range b C
    by_contra no
    have := r.pcs.pay C hc (cap_bad.mp (by omega))
    omega
  obtain ⟨W,hw,f⟩ := r.short
  have le := Finset.sum_le_sum (s:=touched F W) (fun _ h => up _ (touch_sub h))
  rw [Finset.sum_const,smul_eq_mul] at le
  have sh := f.short
  unfold Short at sh
  rw [Finset.sum_congr rfl (fun _ h => cap2 _ (touch_sub h)),Finset.sum_const,smul_eq_mul] at sh
  have h := (pair_size_lower (fun _ h => r.sizes (hw h))).trans f.paid
  change Psi.marks F W b ≤ _ at le
  omega

theorem count2 : (comps F).card ≤ 2 := Nat.le_of_lt_succ (lt_of_le_of_ne r.cap3 r.not3)

theorem joins : (K \ F).card ≤ 1 := by
  have := r.weight_eq
  have := r.count2
  have := r.pcs.sum_val
  have := Finset.sum_nonneg (s:=comps F) r.pcs.pos
  have := r.cap
  omega

theorem pos : 1 ≤ (comps F).card := by
  obtain ⟨W,_,h⟩ := r.short
  exact h.one.trans (Finset.card_le_card touch_sub)

theorem one_done (n : (comps F).card = 1) : CutFree K ∧ val K ≤ 107 := by
  have c : Connected F := connected_of_ncomp r.pcs.a.inA (by rwa [ncomp_eq_card_comps])
  have h : F ∈ comps F := by rw [comps_eq_singleton c r.pcs.a.inA];simp
  have eq : F = K := by
    apply Finset.Subset.antisymm r.sp.sub
    intro e he
    by_contra no
    exact r.sp.crosses e (Finset.mem_sdiff.mpr ⟨he,no⟩) F h
      (by rw [r.sp.verts_eq];exact edge_subset_verts he)
  rw [← eq]
  have cost' := r.cap
  rw [cost_eq,r.weight_eq] at cost'
  exact ⟨r.pcs.free F h,by omega⟩
end View
#print axioms View.count2
end PA757.Review.Psi
