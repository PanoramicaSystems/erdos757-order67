import HitTest
import S1Arithmetic

/-! Sharpness of the strict order bound. This file has no role in deriving
the exclusion on larger hosts. -/

namespace Review757.S1
open Descent Liu757 OpenProblemsLab.HY
open scoped Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Progression757

theorem hits : noCover 5 (left ++ right) = true := by decide +kernel

theorem coverNumber : τ H = 6 := by
  have u := Liu757.transversal_bound membership
  obtain ⟨T,t⟩ := membership.clean.opt
  have l := noCover_sound hits t.1
  rw [t.2] at l
  rw [supported,size,edgeCount] at u
  omega

/-- Literal counterexample at the excluded endpoint. -/
theorem at_fourteen :
    ∃ E : Finset (Finset ℕ),
    InQ E ∧ Joined E ∧ (verts E).card = 14 ∧
    3 * (verts E).card + E.card = 9 * τ E ∧
    ∃ A B : Finset (Finset ℕ), E = A ∪ B ∧ Disjoint A B ∧
      2 ≤ A.card ∧ 2 ≤ B.card ∧ (verts A ∩ verts B).card = 3 := by
  obtain ⟨eq,d,ca,cb,k⟩ := separated
  have card : (verts H).card = 14 := by rw [supported,size]
  refine ⟨H,membership,Forward.joinedSmall membership ?_,card,?_,left.toFinset,
    right.toFinset,eq,d,by omega,by omega,?_⟩
  · rw [card,edgeCount]; decide
  · rw [card,edgeCount,coverNumber]
  rw [k]
  decide

def X : Pts := {0,195,212,229}
def Y : Pts := {290,408,454,474,490,500,526}

theorem fixedCut : Transfer.Cut (apEdges F) F (X.map toR) (Y.map toR) := by
  have u : X ⊆ V ∧ Y ⊆ V ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧
      (∀ e ∈ H, Disjoint e X ∨ Disjoint e Y) ∧ (V \ (X ∪ Y)).card = 3 := by decide +kernel
  obtain ⟨sx,sy,x,y,d,r,c⟩ := u
  rw [all_edges]
  refine ⟨Finset.map_subset_map.mpr sx,Finset.map_subset_map.mpr sy,Finset.map_nonempty.mpr x,
    Finset.map_nonempty.mpr y,(Finset.disjoint_map toR).mpr d,?_,?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    exact (r a ha).imp (Finset.disjoint_map toR).mpr (Finset.disjoint_map toR).mpr
  unfold F
  rw [← Finset.map_union,← Finset.map_sdiff,Finset.card_map,c]

theorem realNumber : τ (apEdges F) = 6 := by
  obtain ⟨T,t⟩ := (ap_inQ admissible).clean.opt
  have sub := t.sub.trans supp_subset
  obtain ⟨U,rfl⟩ := Transfer.recover toR (S := T) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (sub hx)
    exact ⟨i,rfl⟩)
  rw [all_edges] at t ⊢
  have lo : IsTransversal H U := by
    intro e he
    have n := t.1 (e.map toR) (Finset.mem_map.mpr ⟨e,he,rfl⟩)
    rwa [← Finset.map_inter,Finset.map_nonempty] at n
  have low := tau_le lo
  obtain ⟨K,k⟩ := membership.clean.opt
  have up := tau_le (Transfer.liftCover toR k.1)
  have sz := t.2
  rw [Finset.card_map,k.2,coverNumber] at up
  rw [Finset.card_map] at sz
  rw [coverNumber] at low
  omega

theorem arithmetic_endpoint :
    ∃ A X' Y' : Finset ℝ, Is45 (A : Set ℝ) ∧ A.card = 14 ∧
      Transfer.Cut (apEdges A) A X' Y' ∧
      (∃ S ⊆ A, IsSidon (S : Set ℝ) ∧ S.card = 8) ∧
      (∀ S ⊆ A, IsSidon (S : Set ℝ) → S.card ≤ 8) := by
  have v : F.card = 14 := by rw [F,Finset.card_map,size]
  obtain ⟨U,u,s,h,m⟩ := complement admissible
  rw [realNumber,v] at h
  refine ⟨F,_,_,admissible,v,fixedCut,⟨U,u,s,by omega⟩,?_⟩
  intro S sub a
  have := m S sub a
  omega

end Review757.S1
#print axioms Review757.S1.at_fourteen
#print axioms Review757.S1.arithmetic_endpoint
