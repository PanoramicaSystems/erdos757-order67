module

public import ArrowPath

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Removing seven edges which have a three-point cover. At value five the
remaining marked system would have zero excess, yet still contain a leaf.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H J F : System α} {x : α}
    {X D B : Finset α} {b : α → ℕ} {M L : ℕ}

/-- The multiplicity can be dropped when only survival of an anchor matters. -/
theorem Sufficient.once (hs : Sufficient H b) :
    Sufficient H (fun x => if 0 < b x then 1 else 0) := by
  refine ⟨fun x hx => by simp [hs.1 x hx],?_⟩
  intro A ha hn
  apply (hs.2 A ha hn).trans
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx,hb⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx,hb.imp_left (fun hp => by simp [hp])⟩

theorem Low.seven_budget (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hc : CutFree H) (hm : H.card ≤ M) (hn : H.card ≤ L)
    (hu : U H ≤ 5) (hJ : J ⊆ H) (hj : J.card = 7) (hcov : IsTransversal J X)
    (hX : X.card ≤ 3) (hmany : 7 ≤ D.card) (hD : D ⊆ verts H)
    (hfull : ∀ t ∈ D, deg H t ≤ deg J t) (hB : B.card ≤ 3) (hmark : verts J ⊆ D ∪ B)
    (hb : ∀ t ∈ B, 2 ≤ deg J t) : False := by
  let F := H \ J
  have hf : F ⊆ H := Finset.sdiff_subset
  have hd : H \ F = J := by
    ext g
    simp only [F,Finset.mem_sdiff]
    exact ⟨fun h => Classical.byContradiction (fun n => h.2 ⟨h.1,n⟩),
      fun h => ⟨hJ h,fun h' => h'.2 h⟩⟩
  have hcount := Finset.card_sdiff_add_card_eq_card hf
  rw [hd,hj] at hcount
  have hf' : F ⊂ H := Finset.ssubset_iff_subset_ne.mpr
    ⟨hf,fun h => by rw [h] at hcount; omega⟩
  have hF := ha.mono hf
  have hs := (hc.remark hf').once
  let a : α → ℕ := fun t => if 0 < remark H F 0 t then 1 else 0
  have hk : ∀ t, deg H t = deg F t + deg J t := fun t => by
    rw [deg_split hf,hd]
  have hdF : D ⊆ verts H \ verts F := by
    intro t ht
    refine Finset.mem_sdiff.mpr ⟨hD ht,?_⟩
    intro h
    have := one_le_deg h
    have := hfull _ ht
    have := hk t
    omega
  have hdv := hmany.trans (Finset.card_le_card hdF)
  rw [Finset.card_sdiff_of_subset (verts_mono hf)] at hdv
  have hcnt : ∀ t ∈ verts F, 0 < remark H F 0 t → t ∈ B := by
    intro t ht h
    rw [remark_apply ht,Pi.zero_apply,Nat.zero_add,hd,deg_mem_iff] at h
    exact (Finset.mem_union.mp (hmark h)).resolve_left
      (fun h' => (Finset.mem_sdiff.mp (hdF h')).2 ht)
  have hwt : weight F a ≤ 3 := by
    unfold weight a
    rw [← Finset.card_filter]
    exact (Finset.card_le_card (show _ ⊆ B from fun t ht =>
      hcnt _ (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2)).trans hB
  obtain ⟨T,hT,_⟩ := exists_tauSet hF.inA.edges_nonempty
  have hcov' := transversal_union hT.1 hcov
  rw [show F ∪ J = H from Finset.sdiff_union_of_subset hJ] at hcov'
  have hrest := (tau_le_card hcov').trans (Finset.card_union_le _ _)
  rw [hT.2] at hrest
  have h0 := he.excess_nonneg hF hs (by omega)
  have h2 := hs.two_le_weight
  change 0 ≤ Excess F a at h0
  change 2 * ncomp F ≤ weight F a at h2
  have hU : Excess F a ≤ 0 ∧ 1 ≤ weight F a := by
    have hE : Excess F a = U F + (weight F a : ℤ) - 2 * (ncomp F : ℤ) := Excess_eq
    unfold U at hE hu
    rw [hc.ncomp_eq_one ha.inA] at hu
    omega
  have hpos := hU.2
  unfold weight a at hpos
  rw [← Finset.card_filter] at hpos
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hpos
  obtain ⟨ht,ht'⟩ := Finset.mem_filter.mp ht
  have hdj := hb t (hcnt t ht ht')
  have hh := ha.subcubic t
  have hdf := one_le_deg ht
  have := hk t
  exact hl.noLeaf_zero he hF hs (by omega) (by omega) hU.1 t (by omega)

end PA757
