module

public import ListCheck

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Two small Boolean inequalities for the overlapping blocks of the 31-point example.
All finite checks use kernel evaluation.
-/

@[expose] public section

open Erdos757EightFifteenths
namespace PA757.FiniteCheck

abbrev allowed3 (a b c : Bool) : Prop := (a && b && c) = false

theorem pair_block (x y z : Bool) (h : allowed3 x y z) :
    x.toNat + y.toNat + z.toNat ≤ 1 + (y || z).toNat := by
  decide +revert +kernel

set_option maxHeartbeats 4000000 in
theorem first_block (a b c d e f g h i j : Bool)
    (h1 : allowed3 a b f) (h2 : allowed3 a d g) (h3 : allowed3 b c d)
    (h4 : allowed3 c e g) (h5 : allowed3 c h i) (h6 : allowed3 d f h)
    (h7 : allowed3 e i j) :
    a.toNat + b.toNat + c.toNat + d.toNat + e.toNat +
    f.toNat + g.toNat + h.toNat + i.toNat + j.toNat ≤ 6 := by
  decide +revert +kernel

set_option maxHeartbeats 4000000 in
theorem next_block (x a b c d e f g h i y : Bool)
    (h1 : allowed3 x a d) (h2 : allowed3 a b e) (h3 : allowed3 a c f)
    (h4 : allowed3 a i y) (h5 : allowed3 b d h) (h6 : allowed3 b f i)
    (h7 : allowed3 c e g) (h8 : allowed3 c h i) (h9 : allowed3 f g h) :
    a.toNat + b.toNat + c.toNat + d.toNat + e.toNat +
    f.toNat + g.toNat + h.toNat + i.toNat + (x || y).toNat ≤ 5 + (e || g).toNat := by
  decide +revert +kernel

noncomputable def selected (S : Set ℝ) (a : ℕ) : Bool :=
  open Classical in decide ((a : ℝ) ∈ S)

theorem selected_ap {S : Set ℝ} (hs : IsSidon S) (a b c : ℕ)
    (h : a + c = b + b) (hne : a ≠ b) :
    allowed3 (selected S a) (selected S b) (selected S c) := by
  classical
  by_contra! hn
  have hsel : (selected S a && selected S b && selected S c) = true := by
    exact Bool.eq_true_of_not_eq_false hn
  simp only [selected, Bool.and_eq_true, decide_eq_true_eq] at hsel
  obtain ⟨⟨ha,hb⟩,hc⟩ := hsel
  have hne' : (a : ℝ) ≠ b := by exact_mod_cast hne
  rcases hs _ ha _ hb _ hc _ hb (by exact_mod_cast h) with h'|h' <;> exact hne' h'.1

theorem selected_sum (S : Set ℝ) (l : List ℕ) :
    (l.map (fun a => (selected S a).toNat)).sum = (chosen S l).length := by
  classical
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : (a : ℝ) ∈ S
    · simp [chosen,selected,h,Nat.add_comm] at ih ⊢
      exact ih
    simp [chosen,selected,h] at ih ⊢
    exact ih

theorem selected_card {S : Set ℝ} {l : List ℕ} (hsub : S ⊆ (points l : Set ℝ))
    (hn : l.Nodup) :
    S.ncard = (l.map (fun a => (selected S a).toNat)).sum := by
  rw [selected_sum]
  have hc := card_points (hn.sublist (chosen_sublist S l))
  have hh := congrArg Set.ncard (chosen_eq hsub)
  rw [Set.ncard_coe_finset,hc] at hh
  exact hh.symm

end PA757.FiniteCheck
