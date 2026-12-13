module

public import LowPred

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Two crossing links at the deletion of a cubic corner.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α]

/-- In H the leaf x has cubic corner v and other corner y. Deleting v
gives components A (containing y) and B. The remaining links are pr,qs. -/
structure CrossCase (H : System α) (x v y : α) (A B : System α) (p q r s : α) : Prop where
  star : Star3 H v x y p r q s
  ne : A ≠ B
  components : comps (del H {v}) = {A,B}
  left : A ∈ comps (del H {v})
  right : B ∈ comps (del H {v})
  yA : y ∈ verts A
  pA : p ∈ verts A
  qA : q ∈ verts A
  rB : r ∈ verts B
  sB : s ∈ verts B
  ip : Incomp A y p
  iq : Incomp A y q
  irs : Incomp B r s
  marksA : ∀ t ∈ verts A, 0 < remark H (del H {v}) 0 t ↔ t = y ∨ t = p ∨ t = q
  marksB : ∀ t ∈ verts B, 0 < remark H (del H {v}) 0 t ↔ t = r ∨ t = s
  degree : deg H y = deg A y + 1

end PA757
