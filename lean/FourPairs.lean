import Outside
/- Four pairs at cost through 169 and the three-atom outcome.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem three_tens (a : InA H) (ct : (comps H).card = 3)
    (rows : ∀ C ∈ comps H, Vector C 10 7 4) : Vector H 30 21 12 := by
  have n := sum_card_verts_comps a.edges_nonempty
  have m := sum_card_comps a.edges_nonempty
  have t := tau_eq_sum_comps a.edges_nonempty
  rw [Finset.sum_congr rfl (g:=fun _ => (10:ℕ)) (fun C hc => (rows C hc).verts),
    Finset.sum_const,ct] at n
  rw [Finset.sum_congr rfl (g:=fun _ => (7:ℕ)) (fun C hc => (rows C hc).edges),
    Finset.sum_const,ct] at m
  rw [Finset.sum_congr rfl (g:=fun _ => (4:ℕ)) (fun C hc => (rows C hc).cover),
    Finset.sum_const,ct] at t
  exact ⟨n.symm,m.symm,t⟩

theorem Pieces.tens (p : Pieces T b) (he : Prior M) (i : LocalInput) (m : T.card ≤ M)
    (low : LowMarks T b) (ct : (comps T).card = 3)
    (bad : ∀ C ∈ comps T, BadPair C b) (v : (∑ C ∈ comps T, val C) ≤ 83) :
    Vector T 30 21 12 := by
  apply three_tens p.a.inA ct
  intro C hc
  have h := (deduct_other (fun D hd => p.pay D hd (bad D hd)) hc).trans v
  rw [ct] at h
  have r := he.table i (p.a.component hc) (p.free _ hc)
    ((Finset.card_le_card (isClosedIn_of_mem_comps hc).1).trans m)
    (by omega) (.inr ((bad C hc).has low hc))
  exact (r.ten (by omega)).1

theorem ThreeWay.tens (w : ThreeWay H b F) (he : Prior M) (i : LocalInput) (m : H.card ≤ M)
    (low : LowMarks H b) (a : Allowed H) : Vector H 30 22 12 := by
  have r : Vector F 30 21 12 := by
    apply three_tens w.pcs.a.inA w.three
    intro C hc
    have v := w.limit C hc
    have g := he.table i (w.pcs.a.component hc) (w.pcs.free _ hc) ((w.split.component_card_le hc).trans m)
      (by omega) (.inr ((w.bad C hc).has (low.split a w.split) hc))
    exact (g.ten (by omega)).1
  have := Finset.card_sdiff_add_card_eq_card w.split.sub
  have := r.edges
  have := w.join
  exact ⟨by rw [← w.split.verts_eq,r.verts],by omega,by rw [← w.split.tau_eq,r.cover]⟩

theorem four_pairs (a : InA K) (c : CutFree K) (he : Prior M) (i : LocalInput)
    (s : T ⊆ K) (hd : (verts K \ verts T).card ≤ 2) (cnt : (K \ T).card = 4)
    (pair : ∀ P ∈ linkDemands K T, P.card = 2)
    (at' : Allowed T) (sf : Sufficient T b) (m : T.card + 2 < M)
    (v : cost T b ≤ 169) (w : weight T b = 8) (lm : LowMarks T b)
    (used : UsesMarks T b (linkDemands K T)) (bad : ¬ CanMeet T (linkDemands K T)) :
    Vector T 30 21 12 ∧ 165 ≤ cost T b := by
  let D := linkDemands K T
  have l := he.light i.atom (M+1)
  obtain ⟨F,sp⟩ := he.splits at' sf (by omega) (by omega)
  have p := split_pieces he l at' sp (by omega) (fun _ => by omega) (by omega) (by omega)
  obtain ⟨W,sub,r⟩ := split_failure at' sp p lm used (.of_pairs (fun _ h => (pair _ h).ge))
    (linkDemands_freePairs a s) (fun _ h => (pair _ h).le) bad
  have d4 : D.card = 4 := (links_count a hd).trans cnt
  have ⟨sz,_⟩ := pair_joins_size at'.inA (fun _ h => (pair _ h).ge) sub
  have c1 := r.paid
  have c2 := r.two
  have c3 := r.lt
  have c4 := r.price
  have c5 := (p.short_cost r.short).1
  have v0 := cost_split at'.inA sp
  have h3 : 3 ≤ W.card := by
    by_contra! hn
    have := r.dear l (by intro C hc;have := sp.component_card_le hc; omega)
      (by intro C hc;have := sp.component_card_le hc;omega) (by omega)
    omega
  have none := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp (show (W ∩ (T \ F)).card = 0 by omega))
  have sub' : W ⊆ D := fun _ h => (Finset.mem_union.mp (sub h)).resolve_right
    (Finset.disjoint_left.mp none h)
  have intact' := covers_components at'.inA sp used sub none (by omega)
  have full := outside_one a c s sub' hd (by omega) (show D.card ≤ W.card + 1 by omega)
  obtain ⟨eq,ht⟩ := intact at'.inA sp intact' full
  have c6 := old_marks sp ht at'.inA
  have eq4 : W.card = 4 := by omega
  have ct : (comps F).card = 3 := by rw [eq];rw [ht] at c3 c5;omega
  have hb : ∀ C ∈ comps F, BadPair C (remark T F b) := by
    intro C hc
    have cap := r.short
    rw [Short,ht.trans (congrArg comps eq.symm),eq4,show 4 = (comps F).card + 1 by omega] at cap
    exact cap_one (Nat.le_of_lt_succ cap) hc
  have bill := p.sum_val
  rw [sp.weight_eq at'.inA,ct,w] at bill
  have vec := p.tens he i ((Finset.card_le_card sp.sub).trans (by omega)) r.low ct hb (by omega)
  exact ⟨eq ▸ vec,by omega⟩

#print axioms four_pairs
end PA757.Review.Psi
