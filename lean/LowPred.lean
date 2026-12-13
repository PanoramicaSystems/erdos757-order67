module

public import LeafFacts
public import MarkedComponents

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Interfaces for the small-excess and no-leaf inductions.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F : System α} {M L : ℕ}

/-- The assertions proved at the current order before excluding a leaf. -/
structure LowPartial (H : System α) (M : ℕ) : Prop where
  nonleafPair : U H ≤ 1 → ∀ {x y}, 2 ≤ deg H x → 2 ≤ deg H y → ¬ Incomp H x y
  corner : U H ≤ 1 → ∀ {e}, e ∈ H → ∀ {x y}, x ∈ e → y ∈ e → x ≠ y →
    deg H x = 1 → deg H y = 2
  separated : U H ≤ 1 → ∀ {e f}, e ∈ H → f ∈ H → e ≠ f →
    ∀ {x y}, x ∈ e → y ∈ f → deg H x = 1 → deg H y = 1 → Disjoint e f
  outside : U H ≤ 1 → H.card + 3 ≤ M → ∀ {x y}, x ∈ verts H → y ∈ verts H →
    Incomp H x y → x ≠ y ∧ ∃ e ∈ H, x ∈ e ∧ y ∈ e ∧ (deg H x = 1 ∨ deg H y = 1)

/-- Incompatibilities localize to any splitting. -/
def TerminalInheritance (α : Type*) [DecidableEq α] (M L : ℕ) : Prop :=
  ∀ {H F : System α} {b : α → ℕ}, Allowed H → Connected H → Sufficient H b →
    H.card + 3 ≤ M → H.card < L → Excess H b ≤ 6 → Splits H b F →
    ∀ {x y}, x ∈ verts H → y ∈ verts H → 0 < b x → 0 < b y →
      deg H x ≤ 2 → deg H y ≤ 2 → Incomp H x y →
        ∃ C ∈ comps F, x ∈ verts C ∧ y ∈ verts C ∧ Incomp C x y

/-- The side owning the opposite corner after a cubic corner deletion. -/
structure CubicCorner (H : System α) (v y : α) : Prop where
  degree : deg H y = 2
  count : ncomp (del H {v}) = 2
  side : ∃ C ∈ comps (del H {v}), y ∈ verts C ∧ CutFree C ∧ U C = 1 ∧
    deg C y = 1 ∧ ∀ e ∈ C, y ∈ e → ∀ p ∈ e, p ≠ y →
      p ∈ verts (H \ del H {v}) ∧ deg C p = 2

/-- The auxiliary results on earlier systems, needed in the leaf argument. -/
structure SmallTools (α : Type*) [DecidableEq α] (M L : ℕ) : Prop where
  inheritTerm : TerminalInheritance α M L
  cubicCorner : ∀ {H : System α}, Allowed H → CutFree H → H.card + 2 ≤ M →
    H.card < L → U H ≤ 2 → ∀ {e}, e ∈ H → ∀ {x v y}, x ∈ e → v ∈ e → y ∈ e →
      x ≠ y → v ≠ y → deg H x = 1 → deg H v = 3 → CubicCorner H v y
  adj : ∀ {H : System α}, Allowed H → CutFree H → H.card + 3 ≤ M →
    H.card < L → U H ≤ 2 → ∀ {x y}, x ∈ verts H → y ∈ verts H →
      deg H x ≤ 2 → deg H y ≤ 2 → Incomp H x y → (adjGraph H).Adj x y
  noSquare : ∀ {H : System α}, Allowed H → CutFree H → H.card + 3 ≤ M →
    H.card < L → U H ≤ 2 → ∀ {x y p q}, x ≠ y → p ≠ q →
      x ∈ verts H → y ∈ verts H → p ∈ verts H → q ∈ verts H →
      deg H x ≤ 2 → deg H y ≤ 2 → deg H p ≤ 2 → deg H q ≤ 2 →
      Incomp H x p → Incomp H x q → Incomp H y p → Incomp H y q → False

/-- What the nonpositive-value leaf argument must supply. -/
def ZeroStep (α : Type*) [DecidableEq α] (M : ℕ) : Prop :=
  ∀ {L : ℕ} {H : System α}, Low α M L → SmallTools α M L → Allowed H → CutFree H →
    H.card = L → L ≤ M → LowPartial H M → U H ≤ 0 → ∀ x, deg H x ≠ 1

theorem LowPartial.finish (hp : LowPartial H M) (hn : U H ≤ 0 → ∀ x, deg H x ≠ 1) :
    LowOne H M where
  noLeaf := hn
  pair hu x y hx hy := by
    have dx := one_le_deg hx
    have dy := one_le_deg hy
    have hx' := hn hu x
    have hy' := hn hu y
    exact prescribe_pair_iff.mpr (hp.nonleafPair (by omega) (by omega) (by omega))
  nonleafPair := hp.nonleafPair
  corner := hp.corner
  separated := hp.separated
  outside := hp.outside

end PA757
