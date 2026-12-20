import Application
import S1Data

/-!
## Verifying the arithmetic interpretation of S1

Use the original vertex labels and check every four-element subset.
The signed integer differences inject into the differences in the reals.
Both inclusions for the progression family are proved below.
-/

namespace Review757.S1
open Descent Liu757 OpenProblemsLab.HY
open scoped Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Progression757

noncomputable def F := V.map toR

theorem admissible : Is45 (F : Set ℝ) := by
  intro B sub card
  have h := F.finite_toSet.subset sub
  have m : h.toFinset ⊆ V.map toR := by
    intro x hx
    exact sub (h.mem_toFinset.mp hx)
  obtain ⟨U,eq⟩ := Transfer.recover toR (S := h.toFinset) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (m hx)
    exact ⟨i,rfl⟩)
  rw [← eq,Finset.map_subset_map] at m
  rw [Set.ncard_eq_toFinset_card B h,← eq,Finset.card_map] at card
  have n := differences U (Finset.mem_powersetCard.mpr ⟨m,card⟩)
  rw [← h.coe_toFinset,← eq,← Finset.coe_sub,Set.ncard_coe_finset]
  have l := Finset.card_le_card (transport U)
  rw [Finset.card_map] at l
  exact n.trans l

theorem rows : ∀ e ∈ H, ∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e,
    a < b ∧ b < c ∧ a + c = 2*b ∧ e = {a,b,c} := by decide +kernel

lemma realMem {a : ℕ} (h : a ∈ V) : (a : ℝ) ∈ F :=
  Finset.mem_map.mpr ⟨a,h,rfl⟩

theorem all_edges : apEdges F = H.map (Transfer.onEdges toR) := by
  ext e
  constructor
  · intro u
    obtain ⟨x,y,z,hx,hy,hz,xy,yz,p,rfl⟩ := mem_apEdges.mp u
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp hz
    change (a : ℝ) + (c : ℝ) = 2 * (b : ℝ) at p
    have m := allTriples a ha b hb c hc (Nat.cast_lt.mp xy) (Nat.cast_lt.mp yz) (by exact_mod_cast p)
    refine Finset.mem_map.mpr ⟨_,m,?_⟩
    change Finset.map toR {a,b,c} = _
    simp only [Finset.map_insert, Finset.map_singleton]
  intro u
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp u
  have sub : d ⊆ V := supported ▸ subset_verts hd
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,p,rfl⟩ := rows d hd
  refine mem_apEdges.mpr ⟨a,b,c,realMem (sub ha),realMem (sub hb),realMem (sub hc),
    Nat.cast_lt.mpr ab,Nat.cast_lt.mpr bc,by exact_mod_cast p,?_⟩
  change Finset.map toR {a,b,c} = _
  rw [Finset.map_insert,Finset.map_insert,Finset.map_singleton]
  rfl

theorem membership : InQ H := by
  apply Transfer.pullQ toR
  rw [← all_edges]
  exact ap_inQ admissible

end Review757.S1
#print axioms Review757.S1.membership
