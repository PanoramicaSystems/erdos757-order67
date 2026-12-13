module

public import Hall

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.

A Hall variant with one possible local obstruction. It suffices that
the demands in every obstructing pair can be handled at their unique
common piece, even when the ordinary capacity of that piece is one.
-/

@[expose] public section

namespace PA757

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

theorem hall_capacity_accept {D : Finset ι} (options : ι → Finset β)
    (cap : β → ℕ) (Accept : β → Finset ι → Prop)
    (hlocal : ∀ C, ∀ W ⊆ D, (∀ i ∈ W, C ∈ options i) → W.card ≤ cap C → Accept C W)
    (hall : ∀ W ⊆ D, W.card ≤ ∑ C ∈ W.biUnion options, cap C) :
    ∃ a : β → Finset ι, (∀ C, Accept C (a C)) ∧
      ∀ i ∈ D, ∃ C ∈ options i, i ∈ a C := by
  obtain ⟨a, hcard, hopt, hit, -⟩ := hall_capacity options cap hall
  exact ⟨a, fun C => hlocal C _ (fun i hi => (hopt C i hi).1)
    (fun i hi => (hopt C i hi).2) (hcard C), hit⟩

theorem hall_capacity_reserve {D W : Finset ι} (options : ι → Finset β)
    (cap : β → ℕ) (Accept : β → Finset ι → Prop)
    (hlocal : ∀ C, ∀ R ⊆ D, (∀ i ∈ R, C ∈ options i) → R.card ≤ cap C → Accept C R)
    {C : β} (hWD : W ⊆ D) (hW : W.biUnion options = {C})
    (happly : ∀ i ∈ W, C ∈ options i) (hcap : cap C ≤ W.card) (hOK : Accept C W)
    (hlarger : ∀ R ⊆ D, W.card < R.card → W ⊆ R →
       R.card ≤ ∑ B ∈ R.biUnion options, cap B) :
    ∃ a : β → Finset ι, (∀ B, Accept B (a B)) ∧
      ∀ i ∈ D, ∃ B ∈ options i, i ∈ a B := by
  let choices := fun i => (options i).erase C
  have hsmall : ∀ R ⊆ D \ W, R.card ≤ ∑ B ∈ R.biUnion choices, cap B := by
    intro R hR
    rcases R.eq_empty_or_nonempty with he | he
    · simp [he]
    have dis : Disjoint W R := by
      exact Finset.disjoint_left.mpr fun _ hw hr => (Finset.mem_sdiff.mp (hR hr)).2 hw
    have hu : W ∪ R ⊆ D :=
      Finset.union_subset hWD (Finset.Subset.trans hR Finset.sdiff_subset)
    have hbig := hlarger (W ∪ R) hu (by
      rw [Finset.card_union_of_disjoint dis]; exact Nat.lt_add_of_pos_right he.card_pos)
      Finset.subset_union_left
    have hs : (W ∪ R).biUnion options ⊆ insert C (R.biUnion choices) := by
      rw [Finset.union_biUnion, hW]
      intro B hB
      rcases Finset.mem_union.mp hB with hh | hh
      · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hh))
      · by_cases h : B = C
        · exact Finset.mem_insert.mpr (Or.inl h)
        obtain ⟨i,hi,hbi⟩ := Finset.mem_biUnion.mp hh
        exact Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_erase.mpr ⟨h,hbi⟩⟩)
    have ht := hbig.trans (Finset.sum_le_sum_of_subset hs)
    have hc : C ∉ R.biUnion choices := by simp [choices]
    rw [Finset.sum_insert hc, Finset.card_union_of_disjoint dis] at ht
    omega
  obtain ⟨a, hcard, hopt, hit, -⟩ := hall_capacity choices cap hsmall
  refine ⟨fun B => if B = C then W else a B, ?_, ?_⟩
  · intro B
    by_cases h : B = C
    · subst B; simpa using hOK
    simp only [ite_eq_right h]
    apply hlocal B _ _ _ (hcard B)
    · exact fun i hi => (Finset.mem_sdiff.mp (hopt B i hi).1).1
    · exact fun i hi => (Finset.mem_erase.mp (hopt B i hi).2).2
  · intro i hi
    by_cases hw : i ∈ W
    · exact ⟨C,happly i hw,by simpa using hw⟩
    obtain ⟨B, hb, hiB⟩ := hit i (Finset.mem_sdiff.mpr ⟨hi,hw⟩)
    obtain ⟨hne, ho⟩ := Finset.mem_erase.mp hb
    exact ⟨B,ho,by simpa [hne] using hiB⟩

theorem hall_capacity_pair_exception {D : Finset ι} (options : ι → Finset β)
    (cap : β → ℕ) (Accept : β → Finset ι → Prop)
    (hopt : ∀ i ∈ D, (options i).Nonempty) (hcap : ∀ C, 1 ≤ cap C)
    (hlocal : ∀ C, ∀ W ⊆ D, (∀ i ∈ W, C ∈ options i) → W.card ≤ cap C → Accept C W)
    (hp : ∀ W ⊆ D, W.card = 2 → ∀ C, W.biUnion options = {C} → cap C = 1 → Accept C W)
    (hbig : ∀ W ⊆ D, 3 ≤ W.card → W.card ≤ ∑ C ∈ W.biUnion options, cap C) :
    ∃ a : β → Finset ι, (∀ C, Accept C (a C)) ∧
      ∀ i ∈ D, ∃ C ∈ options i, i ∈ a C := by
  by_cases hall : ∀ W ⊆ D, W.card ≤ ∑ C ∈ W.biUnion options, cap C
  · exact hall_capacity_accept options cap Accept hlocal hall
  push Not at hall
  obtain ⟨W, hWD, hf⟩ := hall
  have hpos : 0 < W.card := lt_of_le_of_lt (Nat.zero_le _) hf
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
  obtain ⟨B,hB⟩ := hopt i (hWD hi)
  have hn : 0 < (W.biUnion options).card :=
    Finset.card_pos.mpr ⟨B, Finset.mem_biUnion.mpr ⟨i,hi,hB⟩⟩
  have hc : (W.biUnion options).card ≤ ∑ C ∈ W.biUnion options, cap C := by
    simpa using Finset.sum_le_sum (s := W.biUnion options)
      (f := fun _ => 1) (g := cap) (fun C _ => hcap C)
  have hlt : W.card < 3 := lt_of_not_ge fun h => hf.not_ge (hbig W hWD h)
  have hW : W.card = 2 := by omega
  obtain ⟨C,hC⟩ := Finset.card_eq_one.mp (show (W.biUnion options).card = 1 by omega)
  rw [hC, Finset.sum_singleton] at hf
  have h1 : cap C = 1 := by have := hcap C; omega
  apply hall_capacity_reserve options cap Accept hlocal hWD hC _ hf.le (hp W hWD hW C hC h1)
  · exact fun R hR hs _ => hbig R hR (by omega)
  · intro j hj
    obtain ⟨B,hB⟩ := hopt j (hWD hj)
    have h : B ∈ W.biUnion options := Finset.mem_biUnion.mpr ⟨j,hj,hB⟩
    rw [hC, Finset.mem_singleton] at h
    exact h ▸ hB

end PA757
