import ChainUpper

/- Pan Arabica Systems, 12 December 2026.
   An unconditional necessary condition for a counterexample at order 67.
   This reduction uses only the imported results proved here.  -/
open E757 Erdos757EightFifteenths
namespace PA757
theorem obstruction67 {F : Finset ℝ} (h : Is45 (F : Set ℝ)) (hf : F.card = 67)
    (bad : ∀ S : Finset ℝ, S ⊆ F → IsSidon (S : Set ℝ) → S.card ≤ 37) :
    verts (apEdges F) = F ∧ ncomp (apEdges F) = 1 ∧
    (apEdges F).card = 65 ∧ tau (apEdges F) = 30 ∧
    (∀ x ∈ F, deg (apEdges F) x ≤ 4 ∧ tau (del (apEdges F) {x}) = 29 ∧
      (deg (apEdges F) x = 4 → (verts (del (apEdges F) {x})).card = 66)) ∧
    (∀ K : System ℝ, K ⊂ apEdges F → tau K ≤ 29) := by
  have ha := apEdges_inA h
  have hs := apEdges_sparse h
  obtain ⟨S, hS, hsS, htS⟩ := sidon_complement h
  have hb := bad S hS hsS
  have hne : (apEdges F).Nonempty := by
    rcases (apEdges F).eq_empty_or_nonempty with h0 | hp
    · rw [h0, tau_empty] at htS
      omega
    · exact hp
  have hv := Finset.card_le_card (ap_verts_subset F)
  have hc := one_le_ncomp ha.edges_nonempty hne
  have hr := card_add_two_ncomp_le ha.1.card3 hs
  have ht := sparse_inequality ha hs
  have hvF : verts (apEdges F) = F :=
    Finset.eq_of_subset_of_card_le (ap_verts_subset F) (by omega)
  refine ⟨hvF, by omega, by omega, by omega, ?_, ?_⟩
  · intro x hx
    have hy : x ∈ verts (apEdges F) := by rwa [hvF]
    have vd := card_verts_del hy
    have ed := card_eq_card_del_add_deg (apEdges F) x
    have td := tau_le_tau_del_add_one ha.edges_nonempty x
    have sub := del_subset (apEdges F) {x}
    have sd := sparse_inequality (ha.mono sub) (sparse_subset hs sub)
    exact ⟨by omega, by omega, by intro; omega⟩
  · intro K hK
    have hn := Finset.card_lt_card hK
    have hsub : K ⊆ apEdges F := hK.1
    have hsk := sparse_inequality (ha.mono hsub) (sparse_subset hs hsub)
    have hvk : verts K ⊆ verts (apEdges F) := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨e, hsub he, hxe⟩
    have := Finset.card_le_card hvk
    omega
#print axioms obstruction67
end PA757

namespace PA757
/-- The exact residual question is restricted to realizable systems. -/
def Critical67 (F : Finset ℝ) : Prop :=
    Is45 (F : Set ℝ) ∧ F.card = 67 ∧
    verts (apEdges F) = F ∧ ncomp (apEdges F) = 1 ∧
    (apEdges F).card = 65 ∧ tau (apEdges F) = 30 ∧
    (∀ x ∈ F, deg (apEdges F) x ≤ 4 ∧ tau (del (apEdges F) {x}) = 29 ∧
      (deg (apEdges F) x = 4 → (verts (del (apEdges F) {x})).card = 66)) ∧
    (∀ K : System ℝ, K ⊂ apEdges F → tau K ≤ 29)

/-- A two-way reduction. This theorem does not decide whether the obstruction exists. -/
theorem exact67_iff : Chain.Exact 67 38 ↔ ¬ ∃ F, Critical67 F := by
  constructor
  · rintro ⟨hlo, _⟩ ⟨F, h, hn, _, _, _, ht, _, _⟩
    obtain ⟨S, hS, hs, hc⟩ := hlo F h hn
    have hfin : S.Finite := F.finite_toSet.subset hS
    obtain ⟨T, rfl⟩ : ∃ T : Finset ℝ, (T : Set ℝ) = S := ⟨hfin.toFinset, hfin.coe_toFinset⟩
    have hu := sidon_complement_bound (Finset.coe_subset.mp hS) hs
    rw [Set.ncard_coe_finset] at hc
    omega
  · intro hno
    refine ⟨?_, Chain.upper_all 67⟩
    intro F h hf
    by_contra hbad
    apply hno
    refine ⟨F, h, hf, obstruction67 h hf ?_⟩
    intro S hS hs
    by_contra hn
    exact hbad ⟨S, Finset.coe_subset.mpr hS, hs, by rw [Set.ncard_coe_finset]; omega⟩

#print axioms exact67_iff
end PA757
