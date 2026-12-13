import TraceClosure
/- Passing from the supplied Exact formulation to a choice of exactly 38 points.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open Erdos757EightFifteenths
namespace PA757.Review

theorem exact_choice (h : Chain.Exact 67 38) (F : Finset ℝ) (hf : Is45 (F : Set ℝ))
    (hn : F.card = 67) :
    ∃ T : Finset ℝ, T ⊆ F ∧ T.card = 38 ∧ IsSidon (T : Set ℝ) := by
  obtain ⟨S, hs, safe, hc⟩ := h.1 F hf hn
  have fin : S.Finite := F.finite_toSet.subset hs
  obtain ⟨U, rfl⟩ : ∃ U : Finset ℝ, (U : Set ℝ) = S := ⟨fin.toFinset,fin.coe_toFinset⟩
  rw [Set.ncard_coe_finset] at hc
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq hc
  refine ⟨T,sub.trans (Finset.coe_subset.mp hs),size,?_⟩
  intro a ha b hb c hcc d hd eq
  exact safe a (sub ha) b (sub hb) c (sub hcc) d (sub hd) eq

#print axioms exact_choice
end PA757.Review
