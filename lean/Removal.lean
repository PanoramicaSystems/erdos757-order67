module

public import Marking

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.

General counting and transversal lemmas for edge and vertex deletions.
The accounting convention always drops isolated points.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F A B C : System α} {x y : α}
  {X T : Finset α} {b : α → ℕ}

theorem weight_partition (hf : F ⊆ H) (b : α → ℕ) :
    (∑ x ∈ verts H \ verts F, b x) + weight F b = weight H b :=
  Finset.sum_sdiff (verts_mono hf)

/-- Count all marks, including those lost on points that disappear. -/
theorem weight_remark_balance (ha : InA H) (hf : F ⊆ H) (b : α → ℕ) :
    weight F (remark H F b) + (∑ x ∈ verts H \ verts F, (b x + deg H x)) =
      weight H b + 3 * (H \ F).card := by
  rw [weight_remark, Finset.sum_add_distrib]
  have hh : weight H (deg H) = 3 * H.card := sum_deg_eq ha.1
  have hF : weight F (deg F) = 3 * F.card := sum_deg_eq (ha.mono hf).1
  have hd : weight F (deg H) = weight F (deg F) + weight F (deg (H \ F)) := by
    unfold weight
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => deg_split hf x)
  have h1 := weight_partition hf b
  have h2 := weight_partition hf (deg H)
  rw [Finset.card_sdiff_of_subset hf]
  have := Finset.card_le_card hf
  omega

theorem weight_remark_le (ha : InA H) (hf : F ⊆ H) (b : α → ℕ) :
    weight F (remark H F b) + (verts H \ verts F).card ≤
      weight H b + 3 * (H \ F).card := by
  rw [← weight_remark_balance ha hf, Finset.card_eq_sum_ones]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun _ hx =>
    (one_le_deg (Finset.mem_sdiff.mp hx).1).trans (Nat.le_add_left _ _)) _

theorem del_subset (H : System α) (X : Finset α) : del H X ⊆ H :=
  Finset.filter_subset _ _

theorem del_ssubset (hx : X ⊆ verts H) (hne : X.Nonempty) : del H X ⊂ H := by
  obtain ⟨x, hxx⟩ := hne
  obtain ⟨e, he, hxe⟩ := in_verts_iff.mp (hx hxx)
  refine (Finset.ssubset_iff_of_subset (del_subset H X)).mpr ⟨e, he, ?_⟩
  intro hf
  exact Finset.disjoint_left.mp (Finset.mem_filter.mp hf).2 hxe hxx

theorem disjoint_verts_del (H : System α) (X : Finset α) :
    Disjoint (verts (del H X)) X := by
  apply Finset.disjoint_left.mpr
  intro x hx hxX
  obtain ⟨e, he, hxe⟩ := in_verts_iff.mp hx
  exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hxe hxX

theorem removed_subset (hx : X ⊆ verts H) : X ⊆ verts H \ verts (del H X) := by
  intro x hxX
  exact Finset.mem_sdiff.mpr ⟨hx hxX,
    fun h => Finset.disjoint_left.mp (disjoint_verts_del H X) h hxX⟩

theorem card_verts_eq_del (hx : X ⊆ verts H) :
    (verts H).card = (verts (del H X)).card + X.card + (isolates H X).card := by
  unfold isolates
  rw [Finset.card_sdiff_of_subset (removed_subset hx),
    Finset.card_sdiff_of_subset (verts_mono (del_subset H X))]
  have h1 := Finset.card_le_card (removed_subset hx)
  rw [Finset.card_sdiff_of_subset (verts_mono (del_subset H X))] at h1
  have h2 := Finset.card_le_card (verts_mono (del_subset H X))
  omega

theorem weight_del_le (ha : InA H) (hx : X ⊆ verts H) (b : α → ℕ) :
    weight (del H X) (remark H (del H X) b) + (∑ x ∈ X, (b x + deg H x)) +
      (isolates H X).card ≤ weight H b + 3 * (H \ del H X).card := by
  rw [← weight_remark_balance ha (del_subset H X)]
  have hs : (isolates H X).card ≤ ∑ x ∈ isolates H X, (b x + deg H x) := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro x hx'
    exact (one_le_deg (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx').1).1).trans
      (Nat.le_add_left _ _)
  have h := Finset.sum_sdiff (f := fun x => b x + deg H x) (removed_subset hx)
  change (∑ x ∈ isolates H X, (b x + deg H x)) + _ = _ at h
  omega

theorem transversal_del_extend (ht : IsTransversal (del H X) T) :
    IsTransversal H (X ∪ T) := by
  intro e he
  by_cases hd : Disjoint e X
  · exact isTransversal_mono Finset.subset_union_right ht e
      (Finset.mem_filter.mpr ⟨he, hd⟩)
  obtain ⟨x, hx, hxX⟩ := Finset.not_disjoint_iff.mp hd
  exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_union.mpr (Or.inl hxX)⟩⟩

theorem transversal_del_restrict (ht : IsTransversal H T) (X : Finset α) :
    IsTransversal (del H X) (T \ X) := by
  intro e he
  obtain ⟨he, hd⟩ := Finset.mem_filter.mp he
  obtain ⟨x, hx⟩ := ht e he
  obtain ⟨hx, hxt⟩ := Finset.mem_inter.mp hx
  exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr
    ⟨hxt, Finset.disjoint_left.mp hd hx⟩⟩⟩

theorem tau_del_bounds (ha : InA H) (X : Finset α) :
    tau (del H X) ≤ tau H ∧ tau H ≤ tau (del H X) + X.card := by
  obtain ⟨T, ht, -⟩ := exists_tauSet (ha.mono (del_subset H X)).edges_nonempty
  have hu := tau_le_card (transversal_del_extend ht.1)
  have hc := Finset.card_union_le X T
  have he := ht.2
  exact ⟨tau_mono ha.edges_nonempty (del_subset H X), by omega⟩

theorem canPrescribe_iff (ha : InA H) :
    CanPrescribe H X ↔ tau H = tau (del H X) + X.card := by
  constructor
  · rintro ⟨T, ht, hx⟩
    have h := tau_le_card (transversal_del_restrict ht.1 X)
    rw [Finset.card_sdiff_of_subset hx, ht.2] at h
    have hi := Finset.card_le_card hx
    rw [ht.2] at hi
    have := (tau_del_bounds ha X).2
    omega
  · intro ht
    obtain ⟨T, hT, hsub⟩ := exists_tauSet (ha.mono (del_subset H X)).edges_nonempty
    refine ⟨X ∪ T, ⟨transversal_del_extend hT.1, ?_⟩, Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint (Disjoint.mono_right hsub (disjoint_verts_del H X).symm),
      hT.2, ht, Nat.add_comm]

theorem available_iff (ha : InA H) :
    Available H x ↔ tau H = tau (del H {x}) + 1 := by
  simpa [CanPrescribe, Available] using (canPrescribe_iff (X := {x}) ha)

theorem incomp_del_le (ha : InA H) (hxy : x ≠ y) (hi : Incomp H x y) :
    tau H ≤ tau (del H {x,y}) + 1 := by
  have hp : ¬ CanPrescribe H {x,y} := by
    rintro ⟨T, ht, hsub⟩
    exact hi _ ht ⟨hsub (by simp), hsub (by simp)⟩
  rw [canPrescribe_iff ha, Finset.card_pair hxy] at hp
  have ht := (tau_del_bounds ha {x,y}).2
  rw [Finset.card_pair hxy] at ht
  omega

theorem U_del (ha : InA H) (hc : Connected H) (hx : X ⊆ verts H) :
    U (del H X) = U H - 8 * ((X.card : ℤ) + (isolates H X).card) -
      7 * ((H \ del H X).card : ℤ) + 4 * ((ncomp (del H X) : ℤ) - 1) +
      33 * ((tau H : ℤ) - tau (del H X)) := by
  have hn := card_verts_eq_del hx
  have hm := Finset.card_le_card (del_subset H X)
  have hk := hc.ncomp_eq_one ha
  unfold U
  rw [Finset.card_sdiff_of_subset (del_subset H X)]
  omega

end PA757
