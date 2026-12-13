module

public import AnchorAPI

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.

Counting separately in the components. The weights in these identities
are ambient functions counted only on the relevant vertex set.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C : System α} {b : α → ℕ}

theorem biUnion_verts_comps (ha : InA H) :
    (comps H).biUnion verts = verts H := by
  conv_rhs => rw [← biUnion_comps ha.edges_nonempty]
  simp only [verts, Finset.biUnion_biUnion, id]
  rfl

theorem sum_ncomp_comps (H : System α) :
    ∑ C ∈ comps H, ncomp C = ncomp H := by
  rw [Finset.sum_const_nat (m := 1) (fun C hc => ncomp_of_mem_comps hc),
    ncomp_eq_card_comps, mul_one]

theorem sum_weight_comps (ha : InA H) (b : α → ℕ) :
    ∑ C ∈ comps H, weight C b = weight H b := by
  unfold weight
  rw [← biUnion_verts_comps ha, Finset.sum_biUnion (comps_pairwiseDisjoint H)]

theorem sum_U_comps (ha : InA H) :
    ∑ C ∈ comps H, U C = U H := by
  unfold U
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Nat.cast_sum, sum_card_verts_comps ha.edges_nonempty, sum_card_comps ha.edges_nonempty,
    sum_ncomp_comps, ← tau_eq_sum_comps ha.edges_nonempty]

theorem sum_Excess_comps (ha : InA H) (b : α → ℕ) :
    ∑ C ∈ comps H, Excess C b = Excess H b := by
  simp only [Excess_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Nat.cast_sum, sum_U_comps ha, sum_weight_comps ha, sum_ncomp_comps]

@[simp] theorem weight_restrictMarks (H : System α) (b : α → ℕ) :
    weight H (restrictMarks H b) = weight H b :=
  Finset.sum_congr rfl fun _ hx => restrictMarks_apply hx

@[simp] theorem Excess_restrictMarks (H : System α) (b : α → ℕ) :
    Excess H (restrictMarks H b) = Excess H b := by
  rw [Excess_eq, Excess_eq, weight_restrictMarks]

theorem sum_weight_restrictMarks_comps (ha : InA H) (b : α → ℕ) :
    ∑ C ∈ comps H, weight C (restrictMarks C b) = weight H b := by
  simpa using sum_weight_comps ha b

theorem sum_Excess_restrictMarks_comps (ha : InA H) (b : α → ℕ) :
    ∑ C ∈ comps H, Excess C (restrictMarks C b) = Excess H b := by
  simpa using sum_Excess_comps ha b

/-- Double counting valid also for demands of different sizes. -/
theorem sum_deg_card (D : System α) :
    ∑ x ∈ verts D, deg D x = ∑ e ∈ D, e.card := by
  unfold deg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.card_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_verts_of_mem he h, h⟩⟩

theorem sum_deg_over {D : System α} {V : Finset α} (hv : verts D ⊆ V) :
    ∑ x ∈ V, deg D x = ∑ e ∈ D, e.card := by
  rw [← sum_deg_card]
  exact (Finset.sum_subset hv fun x _ hx => Nat.eq_zero_of_not_pos
    (fun hd => hx (mem_verts_of_deg_pos hd))).symm

theorem Splits.weight_eq (hs : Splits H b F) (ha : InA H) :
    weight F (remark H F b) = weight H b + 3 * (H \ F).card := by
  have hv : verts (H \ F) ⊆ verts F := by rw [hs.verts_eq]; exact verts_mono Finset.sdiff_subset
  have hd : ∑ x ∈ verts F, deg (H \ F) x = 3 * (H \ F).card := by
    rw [sum_deg_over hv, ← sum_deg_card]
    exact sum_deg_eq (ha.mono Finset.sdiff_subset).1
  unfold weight
  rw [Finset.sum_congr (s₂ := verts F) rfl (fun _ hx => remark_apply (H := H) (b := b) hx),
    Finset.sum_add_distrib, hd, hs.verts_eq]

theorem Splits.U_eq (hs : Splits H b F) :
    U F = U H - 7 * ((H \ F).card : ℤ) + 4 * ((ncomp F : ℤ) - ncomp H) := by
  have hcard := Finset.card_sdiff_add_card_eq_card hs.sub
  unfold U
  rw [hs.verts_eq, hs.tau_eq]
  omega

theorem Splits.excess_eq (hs : Splits H b F) (ha : InA H) :
    Excess F (remark H F b) =
      Excess H b - 4 * ((H \ F).card : ℤ) + 2 * ((ncomp F : ℤ) - ncomp H) := by
  rw [Excess_eq, Excess_eq, hs.weight_eq ha, hs.U_eq]
  omega

end PA757
