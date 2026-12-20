import SurvivingPaths
import Equivalence
import Connectivity

/-! The connectivity result with cuts measured by nonexistence of paths and
the class, connectedness and optimal cover spelled out in Wording. -/

namespace Questions757
open Wording757
open Review757 (Connectivity unique_cut)

variable {E : Family} {C D : Points}

def hypothesis (E : Family) : Prop :=
  triples E ∧ noSeven E ∧ noEight E ∧ connected E ∧ E.Nonempty ∧
   ∃ k, leastCover E k ∧ 3 * (support E).card + E.card = 9*k

lemma read_hypothesis (h : hypothesis E) :
    Liu757.InQ E ∧ Liu757.Joined E ∧ E.Nonempty ∧
      3 * (support E).card + E.card = 9 * Liu757.τ E := by
  obtain ⟨t,a,b,c,n,k,l,e⟩ := h
  have q := class_iff.mp ⟨t,a,b⟩
  rw [(cost_iff q).mp l] at e
  exact ⟨q,connected_iff.mp c,n,e⟩

lemma equivalent_cuts {k : ℕ} :
    connectivity (adjacent E) (support E) k ↔ Connectivity E k :=
  path_minimum (E := E) (V := support E) (r := adjacent E) (fun _ _ => Iff.rfl)

theorem graph_question (h : hypothesis E) :
    (Review757.S1.IsS1 E ∧ connectivity (adjacent E) (support E) 3) ∨
    (¬ Review757.S1.IsS1 E ∧ connectivity (adjacent E) (support E) 4) := by
  obtain ⟨q,j,n,e⟩ := read_hypothesis h
  rw [equivalent_cuts,equivalent_cuts]
  exact Review757.connectivity q j n e

theorem same_deletion (h : hypothesis E)
    (a : separates (adjacent E) (support E) C) (sc : C.card ≤ 3)
    (b : separates (adjacent E) (support E) D) (sd : D.card ≤ 3) : C = D := by
  obtain ⟨q,j,_,e⟩ := read_hypothesis h
  obtain ⟨X,Y,s,rfl⟩ := to_sides (E := E) (fun _ _ => Iff.rfl) a
  obtain ⟨U,V,w,rfl⟩ := to_sides (E := E) (fun _ _ => Iff.rfl) b
  exact unique_cut q j e s sc w sd

end Questions757
#print axioms Questions757.graph_question
#print axioms Questions757.same_deletion
