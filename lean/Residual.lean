import Pairs
/- Unused occurrences at a family of pieces.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F D W V C : sys} {b : ℝ → ℕ} {e f : link} {x y : ℝ} {M j : ℕ}

theorem pay_left (m : UsesMarks F b V) (sub : W ⊆ V) :
    size W + marks F W (deg (V \ W)) ≤ marks F W b := m.occupancy_residual sub

theorem no_left (m : UsesMarks F b V) (sub : W ⊆ V) (eq : marks F W b ≤ size W)
    (hc : C ∈ touched F W) (he : e ∈ V) (hit : (e ∩ verts C).Nonempty) : e ∈ W := by
  by_contra h
  have h1 : 1 ≤ marks F W (deg (V \ W)) :=
    (weight_deg_pos (Finset.mem_sdiff.mpr ⟨he,h⟩) hit).trans
      (Finset.single_le_sum (f:=fun C => weight C (deg (V \ W))) (fun _ _ => Nat.zero_le _) hc)
  have := pay_left m sub
  omega

theorem extra_joins (sp : Splits H b F) (c : Connected H) (hj : (H \ F).Nonempty)
    (m : UsesMarks H b D) (sub : W ⊆ D ∪ (H \ F)) (none : Disjoint W (H \ F)) :
    size W + (touched F W).card ≤ marks F W (remark H F b) := by
  apply le_trans _ (pay_left (m.add_joins sp) sub)
  gcongr
  let J := (D ∪ (H \ F)) \ W
  have hh : ∀ C ∈ touched F W, 1 ≤ weight C (deg J) := by
    intro C hc
    obtain ⟨e,he,ht⟩ := sp.join_touches c hj (touch_sub hc)
    exact weight_deg_pos (show e ∈ J from Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_right _ he,Finset.disjoint_right.mp none he⟩) ht
  simpa [marks,J] using Finset.sum_le_sum (s:=touched F W) hh

theorem covers_joins (sp : Splits H b F) (c : Connected H) (hj : (H \ F).Nonempty)
    (m : UsesMarks H b D) (sub : W ⊆ D ∪ (H \ F)) (pos : (touched F W).Nonempty)
    (eq : marks F W (remark H F b) ≤ size W) :
    H \ F ⊆ W ∧ touched F W = comps F := by
  have ww := m.add_joins sp
  have allj : H \ F ⊆ W := by
    by_contra hh
    have h : (H \ F) ∩ W ⊂ H \ F := by
      refine ⟨Finset.inter_subset_left,?_⟩
      intro h
      exact hh (h.trans Finset.inter_subset_right)
    have hv := (verts_mono (Finset.inter_subset_right (s₁:=H \ F) (s₂:=W))).trans
      (verts_subset_meetingFamily (ww.mono sub).onVerts)
    obtain ⟨C,hc,e,he,ht⟩ := sp.join_escapes c touch_sub pos h hv
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    exact hn (Finset.mem_inter.mpr ⟨he,no_left ww sub eq hc (Finset.mem_union_right _ he) ht⟩)
  refine ⟨allj,Finset.Subset.antisymm touch_sub ?_⟩
  intro C hc
  obtain ⟨e,he,ht⟩ := sp.join_touches c hj hc
  exact met_from_touch (allj he) (mem_meetingPieces.mpr ⟨hc,ht⟩)

theorem covers_all (a : InA H) (sp : Splits H b F) (c : Connected H) (hj : (H \ F).Nonempty)
    (m : UsesMarks H b D) (sub : W ⊆ D ∪ (H \ F)) (pos : (touched F W).Nonempty)
    (eq : marks F W (remark H F b) ≤ size W) :
    marks F W (remark H F b) = weight H b + 3 * (H \ F).card := by
  rw [marks,(covers_joins sp c hj m sub pos eq).2,sum_weight_comps (a.mono sp.sub),sp.weight_eq a]

theorem covers_components (a : InA H) (sp : Splits H b F)
    (m : UsesMarks H b D) (sub : W ⊆ D ∪ (H \ F)) (none : Disjoint W (H \ F))
    (eq : marks F W (remark H F b) ≤ size W) : touched F W ⊆ comps H := by
  intro C hc
  have h := touch_sub hc
  have cl := isClosedIn_of_mem_comps h
  refine mem_comps_of_connected_closed a (sp.free C h).connected ⟨cl.1.trans sp.sub,?_⟩
  intro e he hit
  apply cl.2 e _ hit
  by_contra hn
  have hj := Finset.mem_sdiff.mpr ⟨he,hn⟩
  exact Finset.disjoint_right.mp none hj (no_left (m.add_joins sp) sub eq hc
    (Finset.mem_union_right _ hj) (Finset.not_disjoint_iff_nonempty_inter.mp hit))

theorem old_marks (_sp : Splits H b F) (eq : touched F W = comps H) (a : InA H) :
    weight H b ≤ marks F W (remark H F b) := by
  have h := sum_weight_comps a b
  rw [← eq] at h
  rw [← h,marks]
  apply Finset.sum_le_sum
  intro C hc
  apply Finset.sum_le_sum
  intro x hx
  rw [remark_apply (verts_mono (isClosedIn_of_mem_comps (touch_sub hc)).1 hx)]
  omega

theorem demand_size (a : InA H) (pl : PairList W) (sub : W ⊆ D ∪ (H \ F)) :
    2 * W.card + (W ∩ (H \ F)).card ≤ size W + 1 ∧
    3 * W.card ≤ size W + 1 + D.card := by
  let J := H \ F
  have h := (pl.mono (show W \ J ⊆ W from Finset.sdiff_subset)).size_lower
  have h3 : (∑ e ∈ W ∩ J, e.card) = 3 * (W ∩ J).card := by
    rw [Finset.sum_congr rfl (g:=fun _ => (3:ℕ)) (fun e he =>
      a.1.card3 e (Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2).1)]
    simp [Nat.mul_comm,J]
  have hcard := Finset.card_sdiff_add_card_inter W J
  have hs : W \ J ⊆ D := by
    intro e he
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    exact (Finset.mem_union.mp (sub he)).resolve_right hn
  have := Finset.card_le_card hs
  have su : (∑ e ∈ W \ J, e.card) + (∑ e ∈ W ∩ J, e.card) = size W := by
    have hj : Disjoint (W \ J) (W ∩ J) := Finset.disjoint_left.mpr fun _ h g => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp g).2
    rw [← Finset.sum_union hj,
      Finset.sdiff_union_inter]
    rfl
  change 2 * W.card + (W ∩ J).card ≤ size W + 1 ∧ _
  omega

theorem def_two (a : InA H) (sp : Splits H b F) (m : UsesMarks H b D)
    (hc : ncomp H ≤ 2) (hw : 6 ≤ weight H b) (hd : D.card ≤ 3)
    (sub : W ⊆ D ∪ (H \ F)) (r : Failure F (remark H F b) W) (h : W.card ≥ 3)
    (price : cost F (remark H F b) ≤ 128) : False := by
  have ⟨h1,h2⟩ := demand_size a r.pairs sub
  have := r.paid
  have := r.price
  have := r.lt
  have := (r.pcs.short_cost r.short).1
  have none := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp (show (W ∩ (H \ F)).card = 0 by omega))
  have sub' := covers_components a sp m sub none (by omega)
  rw [ncomp_eq_card_comps] at hc
  have eq := Finset.eq_of_subset_of_card_le sub' (by omega)
  have := old_marks sp eq a
  omega

theorem Light.serve128 (l : Light M j) (he : Prior M) (a : Allowed H) (s : Sufficient H b)
    (lm : LowMarks H b) (m : UsesMarks H b D) (pl : PairList D) (fp : FreePairs H D)
    (sm : ∀ e ∈ D, e.card ≤ 2) (hm : H.card + 2 < M) (hn : H.card + 2 < j)
    (hc : ncomp H ≤ 2) (hw : 6 ≤ weight H b) (hd : D.card ≤ 3)
    (cost0 : cost H b ≤ 128) : CanMeet H D := by
  obtain ⟨F,sp⟩ := he.splits a s (by omega) (by omega)
  have p := split_pieces he l a sp (by omega) (fun _ => by omega) (by omega) (by omega)
  by_contra bad
  obtain ⟨W,sub,r⟩ := split_failure a sp p lm m pl fp sm bad
  have := cost_split a.inA sp
  by_cases h : W.card ≥ 3
  · exact def_two a.inA sp m hc hw hd sub r h (by omega)
  have := r.two
  have := r.paid
  have := r.many
  have := r.dear l (by intro C h; have := sp.component_card_le h; omega)
    (by intro C h; have := sp.component_card_le h; omega) (by omega)
  omega

#print axioms Light.serve128
end PA757.Review.Psi
