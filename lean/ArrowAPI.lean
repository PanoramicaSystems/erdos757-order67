module

public import LowPred

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
The five old edges giving a copy after identifying two leaves.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α]

def Arrow (H : System α) (u v : α) : Prop :=
  ∃ x b y z s t : α, ({u,x,b} : Finset α) ∈ H ∧ ({v,y,z} : Finset α) ∈ H ∧
    ({x,y,s} : Finset α) ∈ H ∧ ({x,z,t} : Finset α) ∈ H ∧ ({b,s,t} : Finset α) ∈ H

def SepLeaves (H : System α) (u v : α) : Prop :=
  ∀ e ∈ H, u ∈ e → ∀ f ∈ H, v ∈ f → Disjoint e f

end PA757
