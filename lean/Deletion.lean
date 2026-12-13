module

public import Splitting

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
One-point, incompatible-pair and unavailable-point deletion estimates.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F : System α} {x y : α}
  {X : Finset α} {b : α → ℕ} {M : ℕ}

theorem single_loss_eq (H : System α) (x : α) :
    (H \ del H {x}).card = deg H x := by
  have hh := card_eq_card_del_add_deg H x
  have hm := Finset.card_sdiff_add_card_eq_card (del_subset H {x})
  omega

theorem Connected.single_count (hc : Connected H) (ha : InA H) (hx : x ∈ verts H) :
    ncomp (del H {x}) + (isolates H {x}).card ≤ 2 * deg H x := by
  simpa [isolates, Finset.sdiff_singleton_eq_erase] using
    (ncomp_del_add_lost_le (hc.ncomp_eq_one ha) hx).trans (card_nbrs_le ha.1 x)

theorem Earlier.del_excess (he : Earlier α M) (ha : Allowed H)
    (hm : H.card ≤ M) (hx : X ⊆ verts H) (hn : X.Nonempty)
    (hb : Sufficient (del H X) b) : 0 ≤ Excess (del H X) b :=
  he.excess_nonneg (ha.mono (del_subset H X)) hb
    (lt_of_lt_of_le (Finset.card_lt_card (del_ssubset hx hn)) hm)

/-- One deletion, with the exact transversal drop left in the formula. -/
theorem Earlier.one_del_exact (he : Earlier α M) (ha : Allowed H)
    (hc : CutFree H) (hm : H.card ≤ M) (hx : x ∈ verts H) :
    let F := del H {x}
    0 ≤ Excess F (remark H F 0) ∧
      Excess F (remark H F 0) ≤ U H - 12 - 5 * (deg H x : ℤ) + 2 * (ncomp F : ℤ) -
        9 * ((isolates H {x}).card : ℤ) + 33 * ((tau H : ℤ) - tau F) ∧
      2 * ncomp F + (isolates H {x}).card ≤ 2 * deg H x := by
  have hs : ({x} : Finset α) ⊆ verts H := Finset.singleton_subset_iff.mpr hx
  have hb := hc.remark (del_strict hx)
  have hw := weight_del_le ha.inA hs 0
  rw [Finset.sum_singleton, single_loss_eq] at hw
  have hz : weight H 0 = 0 := by simp [weight]
  simp only [Pi.zero_apply, Nat.zero_add, hz] at hw
  have hk := hb.two_le_weight
  have hu := U_del ha.inA hc.connected hs
  rw [Finset.card_singleton, single_loss_eq] at hu
  exact ⟨he.del_excess ha hm hs (Finset.singleton_nonempty _) hb,
    by rw [Excess_eq]; omega, by omega⟩

theorem Earlier.one_del (he : Earlier α M) (ha : Allowed H)
    (hc : CutFree H) (hm : H.card ≤ M) (hx : x ∈ verts H) :
    let F := del H {x}
    0 ≤ Excess F (remark H F 0) ∧
      Excess F (remark H F 0) ≤ U H + 21 - 5 * (deg H x : ℤ) +
        2 * (ncomp F : ℤ) - 9 * ((isolates H {x}).card : ℤ) ∧
      2 * ncomp F + (isolates H {x}).card ≤ 2 * deg H x := by
  obtain ⟨h1,h2,h3⟩ := he.one_del_exact ha hc hm hx
  have ht := tau_le_tau_del_add_one ha.inA.edges_nonempty x
  exact ⟨h1,by omega,h3⟩

/-- For D lost edges and e equal to one for adjacency and zero otherwise,
d(x) + d(y) = D + e. Using that sum avoids a subtraction in naturals. -/
theorem Earlier.pair_del (he : Earlier α M) (ha : Allowed H) (hc : CutFree H)
    (hm : H.card ≤ M) (hx : x ∈ verts H) (hy : y ∈ verts H) (hne : x ≠ y)
    (hi : Incomp H x y) :
    let F := del H {x,y}
    let D := (H \ F).card
    0 ≤ Excess F (remark H F 0) ∧
      Excess F (remark H F 0) ≤ U H + 13 - 4 * (D : ℤ) - deg H x - deg H y +
        2 * (ncomp F : ℤ) - 9 * ((isolates H {x,y}).card : ℤ) ∧
      2 * ncomp F + (isolates H {x,y}).card + deg H x + deg H y ≤ 3 * D := by
  have hs : ({x,y} : Finset α) ⊆ verts H := Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
  have hn : ({x,y} : Finset α).Nonempty := ⟨x,by simp⟩
  have hb := hc.remark (del_ssubset hs hn)
  have hw := weight_del_le ha.inA hs 0
  rw [Finset.sum_pair hne] at hw
  have hz : weight H 0 = 0 := by simp [weight]
  simp only [Pi.zero_apply, Nat.zero_add, hz] at hw
  have hk := hb.two_le_weight
  have hu := U_del ha.inA hc.connected hs
  rw [Finset.card_pair hne] at hu
  have ht := incomp_del_le ha.inA hne hi
  exact ⟨he.del_excess ha hm hs hn hb, by rw [Excess_eq]; omega, by omega⟩

theorem Earlier.bad_del (he : Earlier α M) (ha : Allowed H) (hc : Connected H)
    (hb : Sufficient H b) (hm : H.card ≤ M) (hx : x ∈ verts H) (hn : ¬ Available H x) :
    let F := del H {x}
    0 ≤ Excess F (remark H F b) ∧
      Excess F (remark H F b) ≤ Excess H b - 10 - 5 * (deg H x : ℤ) +
        2 * (ncomp F : ℤ) - b x - 9 * ((isolates H {x}).card : ℤ) ∧
      ncomp F + (isolates H {x}).card ≤ 2 * deg H x := by
  have hs : ({x} : Finset α) ⊆ verts H := Finset.singleton_subset_iff.mpr hx
  have hw := weight_del_le ha.inA hs b
  rw [Finset.sum_singleton, single_loss_eq] at hw
  have hu := U_del ha.inA hc hs
  rw [Finset.card_singleton, single_loss_eq] at hu
  have ht := tau_del_of_forced ha.inA.edges_nonempty (y := x)
    (fun T hT hxT => hn ⟨T,hT,hxT⟩)
  have hk := hc.ncomp_eq_one ha.inA
  exact ⟨he.del_excess ha hm hs (Finset.singleton_nonempty _) (hb.remark (del_subset H {x})),
    by rw [Excess_eq, Excess_eq]; omega, hc.single_count ha.inA hx⟩

theorem Earlier.bad_U (he : Earlier α M) (ha : Allowed H) (hc : CutFree H)
    (hm : H.card ≤ M) (hx : x ∈ verts H) (hn : ¬ Available H x) :
    12 + 3 * (deg H x : ℤ) ≤ U H := by
  obtain ⟨h1,h2,h3⟩ := he.one_del_exact ha hc hm hx
  have ht := tau_del_of_forced ha.inA.edges_nonempty (y := x)
    (fun T hT hxT => hn ⟨T,hT,hxT⟩)
  omega

theorem Earlier.bad_excess (he : Earlier α M) (ha : Allowed H) (hc : Connected H)
    (hb : Sufficient H b) (hm : H.card ≤ M) (hx : x ∈ verts H) (hn : ¬ Available H x) :
    10 + (deg H x : ℤ) + b x ≤ Excess H b := by
  obtain ⟨h1,h2,h3⟩ := he.bad_del ha hc hb hm hx hn
  omega

theorem Earlier.available_of_U (he : Earlier α M) (ha : Allowed H) (hc : CutFree H)
    (hm : H.card ≤ M) (hu : U H ≤ 14) (hx : x ∈ verts H) : Available H x := by
  by_contra hn
  have hb := he.bad_U ha hc hm hx hn
  have hd := one_le_deg hx
  omega

theorem Earlier.available_of_excess (he : Earlier α M) (ha : Allowed H) (hc : Connected H)
    (hb : Sufficient H b) (hm : H.card ≤ M) (hu : Excess H b ≤ 10)
    (hx : x ∈ verts H) : Available H x := by
  by_contra hn
  have hr := he.bad_excess ha hc hb hm hx hn
  have hd := one_le_deg hx
  omega

theorem Earlier.available_anchor (he : Earlier α M) (ha : Allowed H) (hc : Connected H)
    (hb : Sufficient H b) (hm : H.card ≤ M) (hu : Excess H b ≤ 11)
    (hx : x ∈ verts H) (hmark : 0 < b x) : Available H x := by
  by_contra hn
  have hr := he.bad_excess ha hc hb hm hx hn
  have hd := one_le_deg hx
  omega

end PA757
