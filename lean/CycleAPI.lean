module

public import LowAPI
public import CubicAPI

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Conclusions of Sections 7 and 8 used in Section 9.
-/
@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α]

/-- Cubic neighbours on opposite edges of a degree-two point are adjacent. -/
def Opposite (H : System α) : Prop :=
  ∀ {v a b c d : α}, deg H v = 2 → {v,a,b} ∈ H → {v,c,d} ∈ H →
    ({v,a,b} : Finset α) ≠ {v,c,d} → deg H a = 3 → deg H c = 3 →
    (adjGraph H).Adj a c

/-- No degree-two point has three cubic neighbours. -/
def AtMostTwo (H : System α) : Prop :=
  ∀ {v a b c d : α}, deg H v = 2 → {v,a,b} ∈ H → {v,c,d} ∈ H →
    ({v,a,b} : Finset α) ≠ {v,c,d} → deg H a = 3 → deg H c = 3 →
    deg H b ≠ 3

/-- Every edge contains a cubic point in a system of minimum degree two. -/
def No222 (H : System α) : Prop :=
  ∀ {a b c : α}, {a,b,c} ∈ H → deg H a = 2 → deg H b = 2 → deg H c = 2 → False

/-- Two leaves of a cubic deletion cannot be on intersecting edges, even
if the two edges are equal. -/
def SeparateLeaves (H : System α) : Prop :=
  ∀ {x : α}, deg H x = 3 →
  ∀ {e f}, e ∈ del H {x} → f ∈ del H {x} → ∀ {a b}, a ∈ e → b ∈ f → a ≠ b →
    deg (del H {x}) a = 1 → deg (del H {x}) b = 1 → Disjoint e f

end PA757
