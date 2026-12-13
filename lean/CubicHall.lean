module

public import JoinOccupancy

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Hall obstructions in a connected cubic deletion. Work with the actual
piece capacities, so the proof only needs two incidence counts and
connectivity, without choosing a minimal deficient family.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C D W J : System α} {b : α → ℕ}
  {N : Finset (System α)}

/-- A connected cubic deletion H with a nontrivial splitting F and its
three pair demands D. The old marks need only be given by multiplicity. -/
structure JoinState (H F D : System α) (b : α → ℕ) : Prop where
  inA : InA H
  conn : Connected H
  cut : ¬ CutFree H
  split : Splits H b F
  caps : PieceCaps F (remark H F b)
  low : U H ≤ 3
  marks : UsesMarks H b D
  weight_eq : weight H b = 6
  full : ∀ x ∈ verts H, 0 < b x → x ∈ verts D
  count : D.card = 3
  pairs : ∀ e ∈ D, e.card = 2

namespace JoinState

theorem joins (h : JoinState H F D b) : (H \ F).Nonempty :=
  h.split.joins_nonempty h.inA h.conn h.cut

theorem sizes (h : JoinState H F D b) {e : Finset α} (he : e ∈ D ∪ (H \ F)) :
    e.card = 2 + if e ∈ H \ F then 1 else 0 := by
  split
  · rename_i hj
    exact h.inA.1.card3 e (Finset.mem_sdiff.mp hj).1
  · rename_i hj
    exact h.pairs e ((Finset.mem_union.mp he).resolve_right hj)

theorem disjoint (h : JoinState H F D b) : Disjoint D (H \ F) := by
  refine Finset.disjoint_left.mpr ?_
  intro e he hj
  have := h.pairs e he
  have := h.inA.1.card3 e (Finset.mem_sdiff.mp hj).1
  omega

theorem family_size (h : JoinState H F D b) (hw : W ⊆ D ∪ (H \ F)) :
    (∑ e ∈ W, e.card) = 2 * W.card + (W ∩ (H \ F)).card := by
  rw [Finset.sum_congr (s₂ := W) rfl (fun e he => h.sizes (hw he)),
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm W.card,
    ← Finset.card_filter]
  have ht : W.filter (· ∈ H \ F) = W ∩ (H \ F) := by ext; simp
  rw [ht]

theorem family_joins_le (h : JoinState H F D b) (hw : W ⊆ D ∪ (H \ F)) :
    W.card ≤ (W ∩ (H \ F)).card + 3 := by
  have hs : W \ (H \ F) ⊆ D := by
    intro e he
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    exact (Finset.mem_union.mp (hw he)).resolve_right hn
  have h1 := Finset.card_le_card hs
  have h2 := Finset.card_sdiff_add_card_inter W (H \ F)
  have := h.count
  omega

theorem family_pieces_ge (h : JoinState H F D b) (hw : W ⊆ D ∪ (H \ F))
    (hc : 3 ≤ W.card) : 2 ≤ (W.biUnion (meetingPieces F)).card := by
  have hv := ((h.marks.add_joins h.split).mono hw).onVerts
  by_contra hh
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  have hne : e.Nonempty := Finset.card_pos.mp (by rw [h.sizes (hw he)]; omega)
  obtain ⟨C,hC⟩ := meetingPieces_nonempty hne (Finset.Subset.trans (edge_subset_verts he) hv)
  have hCN : C ∈ W.biUnion (meetingPieces F) := Finset.mem_biUnion.mpr ⟨e,he,hC⟩
  have h1 := Finset.card_pos.mpr ⟨C,hCN⟩
  have h2 : W.biUnion (meetingPieces F) = {C} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hCN)
      (by rw [Finset.card_singleton]; omega)).symm
  have hvC := verts_subset_meetingFamily hv
  rw [h2, Finset.singleton_biUnion] at hvC
  have hc' := meetingPieces_subset F e hC
  have hWD : W ⊆ D := by
    intro f hf
    exact (Finset.mem_union.mp (hw hf)).resolve_right fun hj =>
      h.split.crosses f hj C hc' (Finset.Subset.trans (edge_subset_verts hf) hvC)
  have hEq := Finset.eq_of_subset_of_card_le hWD (h.count ▸ hc)
  obtain ⟨x,hx,hb,hn⟩ := h.split.separates h.cut C hc'
  rw [hEq] at hvC
  exact hn (hvC (h.full x hx hb))

theorem extra_zero_join (h : JoinState H F D b) (hn : N ⊆ comps F)
    (hj : (W ∩ (H \ F)).card = 0) :
    N.card ≤ occupancy N (deg ((D ∪ (H \ F)) \ W)) := by
  have hge : ∀ C ∈ N, 1 ≤ weight C (deg ((D ∪ (H \ F)) \ W)) := by
    intro C hc
    obtain ⟨e,he,ht⟩ := h.split.join_touches h.conn h.joins (hn hc)
    have hew : e ∉ W := by
      intro hw
      have hp := Finset.card_pos.mpr ⟨e,Finset.mem_inter.mpr ⟨hw,he⟩⟩
      omega
    exact weight_deg_pos (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right D he,hew⟩) ht
  simpa [occupancy] using Finset.sum_le_sum (s := N) (f := fun _ => (1 : ℕ))
    (g := fun C => weight C (deg ((D ∪ (H \ F)) \ W))) hge

theorem extra_some_join (h : JoinState H F D b) (hw : W ⊆ D ∪ (H \ F))
    (hc : 3 ≤ W.card) (hj : (W ∩ (H \ F)).card < (H \ F).card) :
    1 ≤ occupancy (W.biUnion (meetingPieces F)) (deg ((D ∪ (H \ F)) \ W)) := by
  have hn := meetingFamily_subset F W
  have hp := Finset.card_pos.mp (show 0 < (W.biUnion (meetingPieces F)).card from
    lt_of_lt_of_le (by decide : 0 < 2) (h.family_pieces_ge hw hc))
  have hproper : W ∩ (H \ F) ⊂ H \ F :=
    ⟨Finset.inter_subset_right, fun hs => hj.not_ge (Finset.card_le_card hs)⟩
  have hsub := verts_subset_meetingFamily (((h.marks.add_joins h.split).mono hw).onVerts)
  obtain ⟨C,hC,e,he,ht⟩ := h.split.join_escapes h.conn hn hp hproper
    (Finset.Subset.trans (verts_mono Finset.inter_subset_left) hsub)
  obtain ⟨he,hnw⟩ := Finset.mem_sdiff.mp he
  have hew : e ∉ W := fun hh => hnw (Finset.mem_inter.mpr ⟨hh,he⟩)
  have hdeg := weight_deg_pos (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right D he,hew⟩) ht
  exact hdeg.trans (Finset.single_le_sum (f := fun C => weight C (deg ((D ∪ (H \ F)) \ W)))
    (fun _ _ => Nat.zero_le _) hC)

theorem every_join (h : JoinState H F D b) (hj : (W ∩ (H \ F)).card = (H \ F).card) :
    W.biUnion (meetingPieces F) = comps F := by
  have hjw : H \ F ⊆ W := by
    have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hj.ge
    exact he ▸ (show W ∩ (H \ F) ⊆ W from Finset.inter_subset_left)
  refine Finset.Subset.antisymm (meetingFamily_subset F W) ?_
  intro C hc
  obtain ⟨e,he,ht⟩ := h.split.join_touches h.conn h.joins hc
  exact Finset.mem_biUnion.mpr ⟨e,hjw he,mem_meetingPieces.mpr ⟨hc,ht⟩⟩

theorem total_weight (h : JoinState H F D b) :
    weight F (remark H F b) = 6 + 3 * (H \ F).card := by
  rw [h.split.weight_eq h.inA,h.weight_eq]

theorem total_excess (h : JoinState H F D b) :
    Excess F (remark H F b) ≤
      7 - 2 * (2 * ((H \ F).card : ℤ) - (comps F).card + 1) := by
  rw [h.split.excess_rank h.inA h.conn,Excess_eq,h.conn.ncomp_eq_one h.inA,
    h.weight_eq,ncomp_eq_card_comps]
  have := h.low
  omega

private theorem count_obstruction (h q w j n c u m : ℕ)
    (h0 : 1 ≤ h) (hq : q ≤ 2 * h + 1) (hw : 3 ≤ w)
    (hj : j ≤ h) (hwj : w ≤ j + 3) (hn : 2 ≤ n) (hnq : n ≤ q)
    (hnc : n ≤ c) (hf : c < w)
    (hlower : 2 * w + j + u ≤ m)
    (hupper : m + 2 * (q - n) ≤ 6 + 3 * h)
    (hocc : (m : ℤ) ≤ c + (7 - 2 * (2 * (h : ℤ) - q + 1)))
    (hu0 : j = 0 → n ≤ u) (hu1 : j < h → 1 ≤ u)
    (hall : j = h → n = q ∧ m = 6 + 3 * h) :
    h = 1 ∧ q = 3 ∧ w = 4 ∧ n = 3 ∧ c = 3 := by
  omega

/-- The only possible deficient family of at least three demands uses one
join and all three links. It has three neighboring pieces of capacity one. -/
theorem large_obstruction (h : JoinState H F D b)
    (hw : W ⊆ D ∪ (H \ F)) (hc : 3 ≤ W.card)
    (hf : (∑ C ∈ W.biUnion (meetingPieces F), pieceCapacity C) < W.card) :
    (H \ F).card = 1 ∧ (comps F).card = 3 ∧ W = D ∪ (H \ F) ∧
      ∑ C ∈ comps F, pieceCapacity C = 3 := by
  let N := W.biUnion (meetingPieces F)
  have hN := meetingFamily_subset F W
  have hq := h.split.rank_nonneg h.inA h.conn
  rw [ncomp_eq_card_comps] at hq
  have hlow := (h.marks.add_joins h.split).occupancy_residual hw
  rw [h.family_size hw] at hlow
  have hup := h.caps.occupancy_upper hN
  rw [h.total_weight] at hup
  have hocc := (h.caps.occupancy_capacity hN).trans (add_le_add_right h.total_excess _)
  have hall : (W ∩ (H \ F)).card = (H \ F).card →
      N.card = (comps F).card ∧ occupancy N (remark H F b) = 6 + 3 * (H \ F).card := by
    intro hj
    unfold N occupancy
    rw [h.every_join hj,sum_weight_comps h.caps.inA,h.total_weight]
    exact ⟨rfl,rfl⟩
  have hh := count_obstruction _ _ _ _ _ _ _ _ h.joins.card_pos hq hc
    (Finset.card_le_card Finset.inter_subset_right) (h.family_joins_le hw)
    (h.family_pieces_ge hw hc) (Finset.card_le_card hN)
    (pieceCapacity_sum_ge_card _) hf hlow hup hocc (h.extra_zero_join hN)
    (h.extra_some_join hw hc) hall
  obtain ⟨h1,h2,h3,h4,h5⟩ := hh
  have hNC := Finset.eq_of_subset_of_card_le hN (by omega)
  rw [hNC] at h5
  exact ⟨h1,h2,Finset.eq_of_subset_of_card_le hw (by
    rw [Finset.card_union_of_disjoint h.disjoint,h.count]; omega),h5⟩

end JoinState
end PA757
