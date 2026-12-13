module

public import Arithmetic

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Exact transfer of the transversal estimate, with the isolate contribution.
-/

@[expose] public section

open E757 Erdos757EightFifteenths
namespace PA757

variable {F S : Finset ℝ}

theorem sidon_complement_bound (hsub : S ⊆ F) (hs : IsSidon (S : Set ℝ)) :
    S.card + tau (apEdges F) ≤ F.card := by
  have ht : IsTransversal (apEdges F) (F \ S) := by
    intro e he
    by_contra hn
    have heS : e ⊆ S := by
      intro x hx
      by_contra h
      exact hn ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_sdiff.mpr ⟨(apEdges_spec he).1 hx,h⟩⟩⟩
    obtain ⟨x,y,z,-,-,-,hxy,-,heq,rfl⟩ := mem_apEdges.mp he
    have hx : x ∈ (S : Set ℝ) := heS (by simp)
    have hy : y ∈ (S : Set ℝ) := heS (by simp)
    have hz : z ∈ (S : Set ℝ) := heS (by simp)
    rcases hs x hx y hy z hz y hy (by linarith) with h|h <;> exact hxy.ne h.1
  have h := tau_le_card ht
  rw [Finset.card_sdiff_of_subset hsub] at h
  have := Finset.card_le_card hsub
  omega

theorem arithmetic_with_isolates (hi : I11 ℝ) {F : Finset ℝ} (h : Is45 (F : Set ℝ)) :
    ∃ S : Finset ℝ, S ⊆ F ∧ IsSidon (S : Set ℝ) ∧
      6 * F.card + 4 * ncomp (apEdges F) + 5 * (F \ verts (apEdges F)).card ≤ 11 * S.card := by
  obtain ⟨S,hS,hSid,hcard⟩ := sidon_complement h
  have ht := tau_of_i11 hi (apEdges_inA h) (apEdges_sparse h)
  have hv := Finset.card_sdiff_add_card_eq_card (ap_verts_subset F)
  exact ⟨S,hS,hSid,by omega⟩

theorem arithmetic_nonempty (hi : I11 ℝ) {F : Finset ℝ} (h : Is45 (F : Set ℝ))
    (hne : F.Nonempty) :
    ∃ S : Finset ℝ, S ⊆ F ∧ IsSidon (S : Set ℝ) ∧ 6 * F.card + 4 ≤ 11 * S.card := by
  obtain ⟨S,hS,hSid,hcard⟩ := arithmetic_with_isolates hi h
  refine ⟨S,hS,hSid,?_⟩
  rcases (apEdges F).eq_empty_or_nonempty with h0|hp
  · have hi' : (F \ verts (apEdges F)).card = F.card := by simp [h0,verts]
    have := hne.card_pos
    omega
  have := one_le_ncomp (apEdges_inA h).edges_nonempty hp
  omega

end PA757
