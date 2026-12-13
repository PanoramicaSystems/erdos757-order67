module

public import Inactive

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
The marked nonnegativity and splitting lemma under the outer induction
hypothesis. The proof applies to a disconnected input as well.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F G A B C : System α} {x p : α} {b : α → ℕ}
  {M : ℕ}

theorem strict_left_union (hnb : B.Nonempty) (hd : Disjoint A B) : A ⊂ A ∪ B := by
  obtain ⟨e,he⟩ := hnb
  exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
    ⟨e, Finset.mem_union.mpr (Or.inr he), fun he' => Finset.disjoint_left.mp hd he' he⟩

theorem strict_right_union (hna : A.Nonempty) (hd : Disjoint A B) : B ⊂ A ∪ B := by
  rw [Finset.union_comm]
  exact strict_left_union hna hd.symm

theorem split_at_cut (ha : InA (A ∪ B)) (hc : Connected (A ∪ B))
    (hb : Sufficient (A ∪ B) b) (hna : A.Nonempty) (hnb : B.Nonempty)
    (hd : Disjoint A B) (hi : verts A ∩ verts B = {p})
    (ih : SplitIH (A ∪ B)) : SplitBound (A ∪ B) b := by
  have hb' : Sufficient (B ∪ A) b := by rw [Finset.union_comm]; exact hb
  have hi' : verts B ∩ verts A = {p} := (Finset.inter_comm _ _).trans hi
  by_cases hpa : Available A p
  · by_cases hpb : Available B p
    · have heA := (ih _ (strict_left_union hnb hd) _ (hb.branch hi)).1
      have heB := (ih _ (strict_right_union hna hd) _ (hb'.branch hi')).1
      have he := excess_active ha hc hna hnb hd hi hpa hpb b
      exact ⟨by omega, fun h => by omega⟩
    rw [Finset.union_comm] at ha hc ih ⊢
    exact inactive_bound ha hc hb' hnb hna hd.symm hi' hpb ih
  exact inactive_bound ha hc hb hna hnb hd hi hpa ih

theorem split_disjoint (ha : InA (A ∪ B))
    (hb : Sufficient (A ∪ B) b) (hna : A.Nonempty) (hnb : B.Nonempty)
    (hd : Disjoint A B) (hv : Disjoint (verts A) (verts B))
    (ih : SplitIH (A ∪ B)) : SplitBound (A ∪ B) b := by
  have hb' : Sufficient (B ∪ A) b := by rw [Finset.union_comm]; exact hb
  obtain ⟨heA, hf⟩ := ih _ (strict_left_union hnb hd) _ (hb.disjoint_left hv)
  obtain ⟨heB, hg⟩ := ih _ (strict_right_union hna hd) _ (hb'.disjoint_left hv.symm)
  have he := excess_disjoint ha hd hv b
  refine ⟨by omega, fun h => ?_⟩
  obtain ⟨F,hf⟩ := hf (by omega)
  obtain ⟨G,hg⟩ := hg (by omega)
  exact ⟨F ∪ G, hf.disjoint_union hg ha hb hna hnb hd hv⟩

theorem Earlier.splitBound (he : Earlier α M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card ≤ M) (hm' : CutFree H → H.card < M) : SplitBound H b := by
  refine Finset.strongInductionOn (p := fun K => Allowed K → K.card ≤ M →
    (CutFree K → K.card < M) → ∀ (d : α → ℕ), Sufficient K d → SplitBound K d)
    H ?_ ha hm hm' b hb
  intro K ih ha hm hm' b hb
  have ih' : SplitIH K := by
    intro F hf d hd
    have hlt := Finset.card_lt_card hf
    exact ih F hf (ha.mono hf.1) (by omega) (fun _ => by omega) d hd
  rcases K.eq_empty_or_nonempty with h0|hne
  · subst K
    exact ⟨by simp [Excess, U, tau_empty, ncomp, verts],
      fun _ => ⟨∅, Splits.self ha.inA hb (Or.inr rfl)⟩⟩
  by_cases hc : Connected K
  · by_cases hf : CutFree K
    · have hu := he K ha hf (hm' hf)
      have hw := hb.two_le_weight
      exact ⟨by rw [Excess_eq]; omega, fun _ => ⟨K, Splits.self ha.inA hb (Or.inl hf)⟩⟩
    have hn : ¬ ∀ A B : System α, A.Nonempty → B.Nonempty → Disjoint A B →
        A ∪ B = K → 2 ≤ (verts A ∩ verts B).card := fun h => hf ⟨hne,h⟩
    push Not at hn
    obtain ⟨A, B, hna, hnb, hd, hu, hcut⟩ := hn
    have hp := hc.2 A B hna hnb hd hu
    obtain ⟨p, hpi⟩ := Finset.card_eq_one.mp
      (show (verts A ∩ verts B).card = 1 by omega)
    subst K
    exact split_at_cut ha.inA hc hb hna hnb hd hpi ih'
  have hn : ¬ ∀ A B : System α, A.Nonempty → B.Nonempty → Disjoint A B →
      A ∪ B = K → 1 ≤ (verts A ∩ verts B).card := fun h => hc ⟨hne,h⟩
  push Not at hn
  obtain ⟨A, B, hna, hnb, hd, hu, hcut⟩ := hn
  have hv := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp (show (verts A ∩ verts B).card = 0 by omega))
  subst K
  exact split_disjoint ha.inA hb hna hnb hd hv ih'

theorem Earlier.excess_nonneg (he : Earlier α M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card < M) : 0 ≤ Excess H b :=
  (he.splitBound ha hb hm.le (fun _ => hm)).1

theorem Earlier.splits (he : Earlier α M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card < M) (hx : Excess H b ≤ 10) : ∃ F, Splits H b F :=
  (he.splitBound ha hb hm.le (fun _ => hm)).2 hx

theorem Earlier.excess_nonneg_of_cut (he : Earlier α M) (ha : Allowed H)
    (hb : Sufficient H b) (hm : H.card ≤ M) (hc : ¬ CutFree H) : 0 ≤ Excess H b :=
  (he.splitBound ha hb hm (fun h => (hc h).elim)).1

theorem Earlier.splits_of_cut (he : Earlier α M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card ≤ M) (hc : ¬ CutFree H) (hx : Excess H b ≤ 10) : ∃ F, Splits H b F :=
  (he.splitBound ha hb hm (fun h => (hc h).elim)).2 hx

end PA757
