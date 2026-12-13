module

public import CapacitySplit
public import Splitting
public import Removal

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Direct forms of the capacity lemma for use in the structural induction.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C D : System α} {b : α → ℕ} {M L : ℕ}

/-- Availability needed for the individual pieces. -/
theorem Earlier.available_for_piece (he : Earlier α M) (ha : Allowed C)
    (hc : CutFree C) (hm : C.card ≤ M) (hu : U C ≤ 10) :
    ∀ x ∈ verts C, Available C x := by
  intro x hx
  by_contra hn
  have hd := del_strict hx
  have hmark := hc.remark hd
  have hsize := (Finset.card_lt_card hd).trans_le hm
  have hE := he.excess_nonneg (ha.mono hd.1) hmark hsize
  have h2 := hmark.two_le_weight
  have hv : ({x} : Finset α) ⊆ verts C := Finset.singleton_subset_iff.mpr hx
  have hU := U_del ha.inA hc.connected hv
  have hw := weight_del_le ha.inA hv 0
  have hz : weight C 0 = 0 := by simp [weight]
  have ht := tau_del_of_forced ha.inA.edges_nonempty (y := x) (fun T hT hxT => hn ⟨T,hT,hxT⟩)
  rw [Excess_eq] at hE
  rw [Finset.card_singleton] at hU
  rw [hz, Finset.sum_singleton] at hw
  omega

theorem Splits.component_card_le (hs : Splits H b F) (hc : C ∈ comps F) :
    C.card ≤ H.card :=
  Finset.card_le_card (Finset.Subset.trans (isClosedIn_of_mem_comps hc).1 hs.sub)

theorem Low.capacity (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hb : Sufficient H b) (hm : H.card < M) (hL : H.card < L)
    (hx : Excess H b ≤ 10) :
    ∃ F, Splits H b F ∧ PieceCaps F (remark H F b) ∧ ∀ C ∈ comps F, LowOne C M := by
  obtain ⟨F,hs⟩ := he.splits ha hb hm hx
  have haF := ha.mono hs.sub
  have hM : ∀ C ∈ comps F, C.card < M :=
    fun _ hc => (hs.component_card_le hc).trans_lt hm
  have hsmall : ∀ C ∈ comps F, C.card < L :=
    fun _ hc => (hs.component_card_le hc).trans_lt hL
  have hn : ∀ C ∈ comps F, 0 ≤ U C :=
    fun C hc => he C (haF.component hc) (hs.free C hc) (hM C hc)
  have hav : ∀ C ∈ comps F, ∀ x ∈ verts C, Available C x := by
    intro C hc
    exact he.available_for_piece (haF.component hc) (hs.free C hc) (hM C hc).le
      ((hs.piece_excess_le ha.inA hn hc).trans hx)
  exact ⟨F, hs, hl.pieceCaps he haF hs.sufficient hs.free hM hsmall hav,
    fun C hc => hl (haF.component hc) (hs.free C hc) (hsmall C hc)⟩

theorem Low.prescribe_zero (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hb : Sufficient H b) (hm : H.card < M) (hL : H.card < L)
    (hx : Excess H b ≤ 0) {X : Finset α} (hv : X ⊆ verts H) (hX : ∀ x ∈ X, 0 < b x) :
    CanPrescribe H X := by
  obtain ⟨F,hs,hc,hlo⟩ := hl.capacity he ha hb hm hL (by omega)
  exact hs.prescribe_zero ha hc.nonneg hlo hx hv hX

theorem Low.noLeaf_zero (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hb : Sufficient H b) (hm : H.card < M) (hL : H.card < L)
    (hx : Excess H b ≤ 0) (x : α) : deg H x ≠ 1 := by
  obtain ⟨F,hs,hc,hlo⟩ := hl.capacity he ha hb hm hL (by omega)
  exact hs.noLeaf_zero ha.inA hc.nonneg hlo hx x

theorem Low.canMeet_pairs (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hb : Sufficient H b) (hm : H.card < M) (hL : H.card < L)
    (hx : Excess H b ≤ 2) (hd : UsesMarks H b D) (hp : ∀ e ∈ D, 2 ≤ e.card) :
    CanMeet H D := by
  obtain ⟨F,hs,hc,-⟩ := hl.capacity he ha hb hm hL (by omega)
  exact hs.canMeet_pairs ha.inA hc hx hd hp

theorem Low.canMeet_single_pairs (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hb : Sufficient H b) (hm : H.card < M) (hL : H.card < L)
    (hx : Excess H b ≤ 1) (hd : UsesMarks H b D) (hp : PairList D) :
    CanMeet H D := by
  obtain ⟨F,hs,hc,-⟩ := hl.capacity he ha hb hm hL (by omega)
  exact hs.canMeet_single_pairs ha.inA hc hx hd hp

theorem Low.canMeet_free_pairs (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hb : Sufficient H b) (hm : H.card + 3 ≤ M) (hL : H.card < L)
    (hx : Excess H b ≤ 2) (hd : UsesMarks H b D) (hp : PairList D) (hfree : FreePairs H D) :
    CanMeet H D := by
  obtain ⟨F,hs,hc,hlo⟩ := hl.capacity he ha hb (by omega) hL (by omega)
  exact hs.canMeet_free_pairs ha.inA hc hx hd hp hfree hlo
    (fun C hC => by have := hs.component_card_le hC; omega)

end PA757
