module

public import LowPred

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Interface for the exclusion of three pairwise incompatible terminals.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α]

/-- The three-terminal case of the small-excess argument. -/
def TripleBound (α : Type*) [DecidableEq α] (M : ℕ) : Prop :=
  ∀ {K : System α} {b : α → ℕ}, Allowed K → Connected K → Sufficient K b →
    K.card + 4 ≤ M → Excess K b ≤ 6 → weight K b = 3 →
    ∀ {x y z : α}, x ∈ verts K → y ∈ verts K → z ∈ verts K →
      x ≠ y → x ≠ z → y ≠ z → 0 < b x → 0 < b y → 0 < b z →
      deg K x ≤ 2 → deg K y ≤ 2 → deg K z ≤ 2 →
      Incomp K x y → Incomp K x z → Incomp K y z → K.card = 1

end PA757
