module

public import Demands
public import LowAPI
public import Marking

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Local capacities and the lower bound on total neighboring capacity in
the small-excess induction.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C D W : System α} {b : α → ℕ}
  {M L : ℕ}

/-- A piece with zero potential accepts two arbitrary prescriptions.
Every other piece is asked for at most one. -/
noncomputable def pieceCapacity (C : System α) : ℕ :=
  if U C = 0 then 2 else 1

theorem pieceCapacity_pos (C : System α) : 1 ≤ pieceCapacity C := by
  unfold pieceCapacity; split <;> decide

/-- Facts about the pieces used by the capacity argument. -/
structure PieceCaps (F : System α) (b : α → ℕ) : Prop where
  inA : InA F
  nonneg : ∀ C ∈ comps F, 0 ≤ U C
  anchors : ∀ C ∈ comps F, 2 ≤ weight C b
  prescribe : ∀ C ∈ comps F, ∀ X ⊆ verts C, X.card ≤ pieceCapacity C → CanPrescribe C X

theorem LowOne.prescribe_capacity (h : LowOne C M) (ha : InA C)
    (hav : ∀ x ∈ verts C, Available C x) :
    ∀ X ⊆ verts C, X.card ≤ pieceCapacity C → CanPrescribe C X := by
  intro X hv hk
  unfold pieceCapacity at hk
  rcases X.eq_empty_or_nonempty with hX | hX
  · obtain ⟨T,hT,-⟩ := exists_tauSet ha.edges_nonempty
    exact ⟨T,hT,by simp [hX]⟩
  by_cases he : X.card = 1
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp he
    exact prescribe_singleton_iff.mpr (hav x (hv (Finset.mem_singleton_self x)))
  have hx := hX.card_pos
  split at hk
  · rename_i hu
    obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp (show X.card = 2 by omega)
    exact h.pair hu.le (hv (by simp)) (hv (by simp))
  · omega

theorem Low.pieceCaps (hl : Low α M L) (he : Earlier α M) (ha : Allowed F)
    (hb : Sufficient F b) (hf : ∀ C ∈ comps F, CutFree C)
    (hm : ∀ C ∈ comps F, C.card < M) (hlow : ∀ C ∈ comps F, C.card < L)
    (hav : ∀ C ∈ comps F, ∀ x ∈ verts C, Available C x) :
    PieceCaps F b where
  inA := ha.inA
  nonneg C hc := he C (ha.component hc) (hf C hc) (hm C hc)
  anchors C hc := by
    have h2 := (hb.component hc).two_le_weight
    rw [ncomp_of_mem_comps hc, weight_restrictMarks, mul_one] at h2
    exact h2
  prescribe C hc := (hl (ha.component hc) (hf C hc) (hlow C hc)).prescribe_capacity
    (ha.component hc).inA (hav C hc)

theorem PieceCaps.excess_ge (h : PieceCaps F b) (hc : C ∈ comps F) :
    U C ≤ Excess C b := by
  rw [Excess_eq, ncomp_of_mem_comps hc]
  have := h.anchors C hc
  omega

theorem PieceCaps.excess_nonneg (h : PieceCaps F b) (hc : C ∈ comps F) :
    0 ≤ Excess C b := (h.nonneg C hc).trans (h.excess_ge hc)

theorem PieceCaps.excess_subset (h : PieceCaps F b)
    {P : Finset (System α)} (hp : P ⊆ comps F) :
    ∑ C ∈ P, Excess C b ≤ Excess F b := by
  rw [← sum_Excess_comps h.inA b]
  exact Finset.sum_le_sum_of_subset_of_nonneg hp fun _ hc _ => h.excess_nonneg hc

theorem PieceCaps.excess_le (h : PieceCaps F b) (hc : C ∈ comps F) :
    Excess C b ≤ Excess F b := by
  simpa using h.excess_subset (Finset.singleton_subset_iff.mpr hc)

theorem PieceCaps.weight_le (h : PieceCaps F b) (hc : C ∈ comps F) :
    (weight C b : ℤ) ≤ pieceCapacity C + Excess C b := by
  rw [Excess_eq, ncomp_of_mem_comps hc]
  have := h.nonneg C hc
  unfold pieceCapacity
  split <;> omega

theorem PieceCaps.capacity_bound (h : PieceCaps F b) (hm : UsesMarks F b W) :
    ((∑ e ∈ W, e.card : ℕ) : ℤ) ≤
      ((∑ C ∈ W.biUnion (meetingPieces F), pieceCapacity C : ℕ) : ℤ) + Excess F b := by
  have hsub := meetingFamily_subset F W
  have h1 := Finset.sum_le_sum (s := W.biUnion (meetingPieces F))
    (f := fun C => (weight C b : ℤ))
    (g := fun C => (pieceCapacity C : ℤ) + Excess C b)
    (fun _ hc => h.weight_le (hsub hc))
  rw [Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum] at h1
  exact (Int.ofNat_le.mpr hm.size_le).trans (h1.trans (add_le_add_right (h.excess_subset hsub) _))

theorem PieceCaps.hall_of_size (h : PieceCaps F b) (hm : UsesMarks F b W)
    (hsize : (W.card : ℤ) + Excess F b ≤ ((∑ e ∈ W, e.card : ℕ) : ℤ)) :
    W.card ≤ ∑ C ∈ W.biUnion (meetingPieces F), pieceCapacity C := by
  have := h.capacity_bound hm
  omega

theorem PieceCaps.canMeet_of_hall (h : PieceCaps F b)
    (hall : ∀ W ⊆ D, W.card ≤ ∑ C ∈ W.biUnion (meetingPieces F), pieceCapacity C) :
    CanMeet F D :=
  canMeet_of_capacity h.inA _ h.prescribe hall

theorem PieceCaps.canMeet_zero (h : PieceCaps F b) (he : Excess F b ≤ 0)
    (hm : UsesMarks F b D) (hne : ∀ e ∈ D, e.Nonempty) :
    CanMeet F D := by
  apply h.canMeet_of_hall
  intro W hw
  have hsize : W.card ≤ ∑ e ∈ W, e.card := by
    simpa using Finset.sum_le_sum (s := W) (f := fun _ => (1 : ℕ)) (g := Finset.card)
      (fun e he => (hne e (hw he)).card_pos)
  exact h.hall_of_size (hm.mono hw) (by omega)

end PA757
