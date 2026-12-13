import ExtraMarks
/- A spare marked leaf forces a degree restriction on two unavailable points.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G W : sys} {T X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

theorem UsesMarks.bonus (h : UsesMarks F m W) (hv : ({v}:link) ∈ W)
    (sl : deg W v < m v) : size W < marks F W m := by
  have vt := h.onVerts (mem_verts_of_mem hv (Finset.mem_singleton_self v))
  have hit := met_from_touch hv (meeting_of_mem (mem_comps.mpr ⟨v,vt,rfl⟩)
    (Finset.mem_singleton_self v) (mem_verts_compOf vt))
  have small : UsesMarks F (deg W) W := ⟨h.onVerts,fun _ _ => le_rfl⟩
  exact small.size_le.trans_lt (save_mark h.count sl hit (mem_verts_compOf vt))

theorem Spare.serve (l : Light M (M+1)) (he : Prior M) (a : Allowed H) (sf : Sufficient H m)
    (lm : LowMarks H m) (use : UsesMarks H m (insert {v} D))
    (pl : PairList (insert {v} D)) (fp : FreePairs H (insert {v} D))
    (two : ∀ e ∈ D, e.card = 2) (hm : H.card + 2 < M)
    (hc : comps H ⊆ touched H (insert {v} D))
    (ns : v ≠ s)
    (hsp : ∀ F, Splits H m F → ∀ W, W ⊆ insert {v} D ∪ (H \ F) →
      Spare F W (remark H F m) s ∧
       (cost H m ≤ 136 ∨ deg W v < remark H F m v))
    (opt : (cost H m ≤ 136 ∧ 6 ≤ weight H m ∧ D.card ≤ 2) ∨
      (cost H m ≤ 181 ∧ D.card ≤ 1)) : CanMeet H (insert {v} D) := by
  have hd := Finset.card_insert_le ({v}:link) D
  have sm : ∀ e ∈ insert {v} D, e.card ≤ 2 := by
    intro e h
    rcases Finset.mem_insert.mp h with eq|h
    · simp [eq]
    exact (two _ h).le
  obtain ⟨F,sp⟩ := he.splits a sf (by omega) (by omega)
  have p := split_pieces he l a sp (by omega) (fun _ => by omega) (by omega) (by omega)
  by_contra bad
  obtain ⟨W,sub,r⟩ := split_failure a sp p lm use pl fp sm bad
  obtain ⟨spare,sl⟩ := hsp F sp W sub
  have bound := cost_split a.inA sp
  have := r.two
  have := r.paid
  have := r.many
  have ⟨h1,h2⟩ := demand_size a.inA r.pairs sub
  have := r.price
  have no_v : ({v}:link) ∉ W → W ⊆ D ∪ (H \ F) := by
    intro h e he'
    rcases Finset.mem_union.mp (sub he') with h'|h'
    · exact Finset.mem_union_left _ ((Finset.mem_insert.mp h').resolve_left (fun eq => h (eq ▸ he')))
    exact Finset.mem_union_right _ h'
  by_cases w2 : W.card = 2
  · have mm : ∀ C ∈ comps F, C.card + 2 < M :=
      fun _ h => Nat.lt_of_le_of_lt (Nat.add_le_add_right (sp.component_card_le h) _) hm
    rcases sl with small|high
    · have := spare.price r l mm w2 (k:=3) (fun _ u _ => le_trans (show 3 ≤ size W by omega) u.size_le)
      omega
    have pr := spare.price r l mm w2 (k:=4) (by
      intro m' u eq
      by_cases hv : ({v}:link) ∈ W
      · have := UsesMarks.bonus u hv (by rw [eq _ ns];exact high)
        omega
      have siz : 2 * W.card ≤ size W := by
        apply pair_size_lower
        intro e he'
        rcases Finset.mem_union.mp (no_v hv he') with h|h
        · exact (two _ h).ge
        rw [a.inA.1.card3 _ (Finset.mem_sdiff.mp h).1]
        decide
      have : size W ≤ marks F W m' := u.size_le
      omega)
    omega
  rcases opt with h|h
  · have none := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp (show (W ∩ (H \ F)).card = 0 by omega))
    have sub' := covers_components a.inA sp use sub none (by omega)
    have wD : W ⊆ insert {v} D := fun _ h => (Finset.mem_union.mp (sub h)).resolve_right
      (Finset.disjoint_left.mp none h)
    have eq := Finset.eq_of_subset_of_card_le wD (by omega)
    have eq' := same_seen sp sub' (eq.symm ▸ hc)
    have := old_marks sp eq' a.inA
    omega
  by_cases hv : ({v}:link) ∈ W
  · have := UsesMarks.bonus r.used hv (sl.resolve_left (by omega))
    omega
  have := (demand_size a.inA r.pairs (no_v hv)).2
  omega

#print axioms Spare.serve
end PA757.Review.Psi
