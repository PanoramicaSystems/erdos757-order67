module

public import SparseReduction

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.

The definitions of admissibility and Sidon are those used by Ouahchi.
The argument taking the complement of a minimum transversal adapts the
last section of Solution.lean (Apache 2.0). This version keeps the exact
cardinality, also giving the finite consequence at order 31.
-/

@[expose] public section

open E757 Erdos757EightFifteenths
namespace PA757

variable {α : Type*} [DecidableEq α]

/-- The nonempty components each contribute a saving of at least four. -/
theorem tau_of_i11 (hi : I11 α) {H : System α} (hH : InA H) (hs : Sparse H) :
    11 * tau H + 4 * ncomp H ≤ 5 * (verts H).card := by
  have h := hi H hH hs
  have h' := card_add_two_ncomp_le hH.1.card3 hs
  unfold Good11 at h
  omega

/-- I11 at up to 30 nonisolated points suffices for the order-31 calculation. -/
def I11Through30 (α : Type*) [DecidableEq α] : Prop :=
  ∀ H : System α, InA H → Sparse H → (verts H).card ≤ 30 → Good11 H

theorem through30_of_i11 (hi : I11 α) : I11Through30 α :=
  fun H hH hs _ => hi H hH hs

theorem order31 (hi : I11Through30 α) {H : System α} (hH : InA H)
    (hs : Sparse H) (hn : (verts H).card ≤ 31) :
    tau H ≤ 13 ∧ 9 * tau H ≤ 93 + H.card := by
  have hm : H.card ≤ 29 := by
    rcases H.eq_empty_or_nonempty with h0 | hne
    · simp [h0]
    · have := sparse_count hH hs hne
      omega
  by_cases h30 : (verts H).card ≤ 30
  · have h := hi H hH hs h30
    unfold Good11 at h
    omega
  have h31 : (verts H).card = 31 := by omega
  have hv : (verts H).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (verts H) (deg H) hv
  have hmxd : 3 * H.card ≤ 31 * deg H x := by
    have hd := Finset.sum_le_sum (s := verts H) (f := deg H) (g := fun _ => deg H x) hmax
    rw [sum_deg_eq hH.1, Finset.sum_const, smul_eq_mul, h31] at hd
    exact hd
  have hsub : del H {x} ⊆ H := Finset.filter_subset _ _
  have hnv := card_verts_del hx
  have hme := card_eq_card_del_add_deg H x
  have ht := tau_le_tau_del_add_one hH.edges_nonempty x
  have h := hi _ (hH.mono hsub) (sparse_subset hs hsub) (by omega)
  unfold Good11 at h
  by_cases hsmall : H.card ≤ 5
  · have hx10 : tau H ≤ 10 := by omega
    omega
  by_cases h14 : H.card ≤ 14
  · have hh : (del H {x}).card ≤ 12 := by omega
    have hx11 : tau H ≤ 11 := by omega
    omega
  by_cases h23 : H.card ≤ 23
  · have hh : (del H {x}).card ≤ 20 := by omega
    have hx12 : tau H ≤ 12 := by omega
    omega
  have hh : (del H {x}).card ≤ 26 := by omega
  have hx13 : tau H ≤ 13 := by omega
  omega

theorem ap_verts_subset (F : Finset ℝ) : verts (apEdges F) ⊆ F := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_verts.1 hx
  exact (apEdges_spec he).1 hxe

theorem sidon_complement {F : Finset ℝ} (h : Is45 (F : Set ℝ)) :
    ∃ S : Finset ℝ, S ⊆ F ∧ IsSidon (S : Set ℝ) ∧
      S.card + tau (apEdges F) = F.card := by
  obtain ⟨T, hT, hTv⟩ := exists_tauSet (apEdges_inA h).edges_nonempty
  have hTF : T ⊆ F := Finset.Subset.trans hTv (ap_verts_subset F)
  refine ⟨F \ T, Finset.sdiff_subset, ?_, ?_⟩
  · apply isSidon_of_free h Finset.sdiff_subset
    intro x hx y hy z hz hxy hyz hs
    have hxF := Finset.sdiff_subset hx
    have hyF := Finset.sdiff_subset hy
    have hzF := Finset.sdiff_subset hz
    obtain ⟨w, hw⟩ := hT.1 {x,y,z}
      (mem_apEdges.2 ⟨x, y, z, hxF, hyF, hzF, hxy, hyz, hs, rfl⟩)
    obtain ⟨hwe, hwT⟩ := Finset.mem_inter.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwe
    rcases hwe with rfl | rfl | rfl
    · exact (Finset.mem_sdiff.1 hx).2 hwT
    · exact (Finset.mem_sdiff.1 hy).2 hwT
    · exact (Finset.mem_sdiff.1 hz).2 hwT
  · rw [Finset.card_sdiff_of_subset hTF, ← hT.2]
    exact Nat.sub_add_cancel (Finset.card_le_card hTF)

/-- The two order-31 estimates and a Sidon subset of size at least 18. -/
theorem arithmetic31 (hi : I11Through30 ℝ) {F : Finset ℝ} (h : Is45 (F : Set ℝ))
    (h31 : F.card = 31) :
    tau (apEdges F) ≤ 13 ∧ 9 * tau (apEdges F) ≤ 93 + (apEdges F).card ∧
      ∃ S : Finset ℝ, S ⊆ F ∧ IsSidon (S : Set ℝ) ∧ 18 ≤ S.card := by
  have hv := Finset.card_le_card (ap_verts_subset F)
  obtain ⟨ht, hn⟩ := order31 hi (apEdges_inA h) (apEdges_sparse h) (by omega)
  obtain ⟨S, hs, hSid, he⟩ := sidon_complement h
  exact ⟨ht, hn, S, hs, hSid, by omega⟩

/-- The sparse 11-inequality gives a component-sensitive lower bound. -/
theorem arithmetic_of_i11 (hi : I11 ℝ) {F : Finset ℝ} (h : Is45 (F : Set ℝ)) :
    ∃ S : Finset ℝ, S ⊆ F ∧ IsSidon (S : Set ℝ) ∧
      6 * F.card + 4 * ncomp (apEdges F) ≤ 11 * S.card := by
  obtain ⟨S, hS, hSid, he⟩ := sidon_complement h
  have hv := Finset.card_le_card (ap_verts_subset F)
  have ht := tau_of_i11 hi (apEdges_inA h) (apEdges_sparse h)
  exact ⟨S, hS, hSid, by omega⟩

theorem admissible_of_i11 (hi : I11 ℝ) : IsAdmissible (6 / 11) := by
  intro A ha h45
  obtain ⟨F, rfl⟩ : ∃ F : Finset ℝ, (F : Set ℝ) = A := ⟨ha.toFinset, ha.coe_toFinset⟩
  obtain ⟨S, hS, hSid, hbound⟩ := arithmetic_of_i11 hi (F := F) h45
  refine ⟨(S : Set ℝ), Finset.coe_subset.mpr hS, hSid, ?_⟩
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hnat : 6 * F.card ≤ 11 * S.card := by omega
  have hreal : (6 : ℝ) * F.card ≤ 11 * S.card := by exact_mod_cast hnat
  linarith

theorem admissible_of_u (hu : UStatement ℝ) : IsAdmissible (6 / 11) :=
  admissible_of_i11 (i11_of_u hu)

theorem six_elevenths_le_sSup_of_u (hu : UStatement ℝ) :
    (6 / 11 : ℝ) ≤ sSup {r : ℝ | IsAdmissible r} :=
  le_csSup ⟨1, fun _ hc => admissible_le_one hc⟩ (admissible_of_u hu)

end PA757
