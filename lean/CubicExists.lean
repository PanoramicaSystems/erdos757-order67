module

public import Deletion

/-!
Pan Arabica Systems. Private proof, 2026-12-12 UTC.
The degree-two case in Section 6. The matching lemmas imported from
Ouahchi are applied directly; the numerical 8/15 bound is unnecessary.
-/
@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H : System α}

/-- In a least counterexample every edge deletion decreases the cover number. -/
theorem Minimum.critical (h : Minimum H) {f : Finset α} (hf : f ∈ H) :
    tau (H.erase f) < tau H := by
  have a := h.allowed.inA
  have hc := h.free.ncomp_eq_one a
  have hs := Finset.erase_ssubset hf
  have hw := weight_remark_le a hs.1 0
  have hz : weight H 0 = 0 := by simp [weight]
  rw [hz, Finset.card_sdiff_of_subset hs.1] at hw
  have hm := Finset.card_erase_add_one hf
  have hn := Finset.card_le_card (verts_mono hs.1)
  have ht := ncomp_erase_le hc hf (a.edges_nonempty _ hf)
  have hk := ht.trans (Finset.card_le_card Finset.inter_subset_left)
  rw [a.1.card3 _ hf] at hk
  have he := h.earlier.excess_nonneg (h.allowed.mono hs.1)
    (h.free.remark hs) (Finset.card_lt_card hs)
  have hneg := h.negative
  rw [Excess_eq] at he
  unfold U at he hneg
  omega

/-- A minimal failure has a cubic vertex. -/
theorem Minimum.cubic (h : Minimum H) : ∃ x, deg H x = 3 := by
  by_contra! hh
  have hd : ∀ v, deg H v ≤ 2 := by
    intro v
    have := h.allowed.subcubic v
    specialize hh v
    omega
  have ha := h.allowed.inA
  have hn := ha.edges_nonempty
  have hc := h.free.ncomp_eq_one ha
  have hm : ∀ f ∈ H, ∃ M, IsMaxMatching H M ∧ Disjoint f M := by
    intro f hf
    have hs := Finset.erase_subset f H
    obtain ⟨T, hT, -⟩ := exists_tauSet (ha.mono hs).edges_nonempty
    have hd' := fun v => (PA757.deg_mono hs v).trans (hd v)
    obtain ⟨M, hM, hcard⟩ := exists_matching_of_transversal hd' hT.1
    obtain ⟨hMH, hdisj⟩ := hM.of_erase hd hf
    refine ⟨M, ⟨hMH, ?_⟩, hdisj⟩
    intro M' hM'
    have h1 := tau_add_card_le hn hM'
    have h2 := h.critical hf
    have h3 := Finset.card_erase_add_one hf
    have h4 := hT.2
    omega
  have hr : ∀ f ∈ H, ∀ g ∈ H, (lineGraph H).Reachable f g :=
    fun f hf g hg => lineGraph_reachable hc hf hg (hn f hf) (hn g hg)
  obtain ⟨M, hM⟩ := exists_maxMatching H
  have h1 := card_missed_le_one hd hm hr hM
  have h2 := card_missed_add hM.1
  have h3 := tau_add_card_maxMatching hn hd hM
  have h4 := card_verts_add_deg2 ha.1 hd
  have h5 : ((verts H).filter (fun v => deg H v = 2)).card ≤ (verts H).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have h6 := card_deg2_le_choose ha.1
  have hneg := h.negative
  unfold U at hneg
  by_cases hsmall : H.card = 1
  · rw [hsmall] at h6
    have h0 : Nat.choose 1 2 = 0 := by decide
    omega
  by_cases hsmall' : H.card = 3
  · rw [hsmall'] at h6
    have h0 : Nat.choose 3 2 = 3 := by decide
    omega
  omega

end PA757
