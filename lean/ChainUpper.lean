module

public import ChainSeeds
public import Formal757

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
An upper bound at every order, followed by a two-sided bound on
the Sidon constant in the vocabulary of Erdős #757.
-/

@[expose] public section

open Erdos757EightFifteenths
namespace PA757.Chain

open FiniteCheck

theorem seeds (n : ℕ) (hn : 2 ≤ n) :
    ∃ l x d, Seed l x d n ((5*n+2)/9) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n < 11
    · interval_cases n
      · exact ⟨_,_,_,base2⟩
      · exact ⟨_,_,_,base3⟩
      · exact ⟨_,_,_,base4⟩
      · exact ⟨_,_,_,base5⟩
      · exact ⟨_,_,_,base6⟩
      · exact ⟨_,_,_,base7⟩
      · exact ⟨_,_,_,base8⟩
      · exact ⟨_,_,_,base9⟩
      exact ⟨_,_,_,base10⟩
    obtain ⟨l,x,d,h⟩ := ih (n-9) (by omega) (by omega)
    have h' := h.next
    rw [show n - 9 + 9 = n by omega,show (5*(n-9)+2)/9+5 = (5*n+2)/9 by omega] at h'
    exact ⟨_,_,_,h'⟩

theorem Upper.of_list {l : List ℕ} {n m : ℕ}
    (hd : l.Nodup) (hg : Good l) (hc : l.length = n) (hle : n ≤ m) : Upper n m := by
  have he := (card_points hd).trans hc
  refine ⟨points l,hg.is45,he,?_⟩
  intro S hs _
  have hl := Set.ncard_le_ncard hs (Finset.finite_toSet (points l))
  rw [Set.ncard_coe_finset,he] at hl
  exact hl.trans hle

theorem upper_all (n : ℕ) : Upper n ((5*n+11)/9) := by
  by_cases h : 2 ≤ n
  · obtain ⟨_,_,_,hb⟩ := seeds n h
    rw [show (5*n+11)/9 = (5*n+2)/9 + 1 by omega]
    exact hb.upper
  have hu : n ≤ 1 := by omega
  interval_cases n
  · exact Upper.of_list (l := []) (by decide) (by decide) rfl (by decide)
  exact Upper.of_list (l := [0]) (by decide) (by decide) rfl (by decide)

theorem admissible_le_five_ninths {r : ℝ} (ha : IsAdmissible r) : r ≤ 5 / 9 := by
  by_contra! hr
  obtain ⟨k,hk⟩ := exists_nat_gt ((2-3*r)/(9*r-5))
  have hp : 0 < 9*r-5 := by linarith
  have hl := (div_lt_iff₀ hp).mp hk
  obtain ⟨F,h,hcard,hall⟩ := base3.chain k
  obtain ⟨S,hs,hSid,hd⟩ := ha F.finite_toSet h
  have hbound := hall S hs hSid
  rw [Set.ncard_coe_finset,hcard] at hd
  have hbound' : (S.ncard : ℝ) ≤ 2 + 5*(k : ℝ) := by exact_mod_cast hbound
  push_cast at hd
  linarith

theorem bracket :
    (6/11 : ℝ) ≤ sSup {r : ℝ | IsAdmissible r} ∧ sSup {r : ℝ | IsAdmissible r} ≤ 5/9 :=
  ⟨six_elevenths_le_sSup,csSup_le ⟨6/11,six_elevenths_admissible⟩
    (fun _ ha => admissible_le_five_ninths ha)⟩

end PA757.Chain
