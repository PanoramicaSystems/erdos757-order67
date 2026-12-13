module

public import AnchorAPI

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Interface for the cubic deletion theorem.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α]

/-- The data after deleting the three edges through one cubic vertex. -/
structure CubicDrop (H : System α) (x : α) : Prop where
  free : CutFree (del H {x})
  potential : U (del H {x}) ≤ 3
  tau_eq : tau H = tau (del H {x}) + 1
  verts_eq : verts (del H {x}) = (verts H).erase x
  card_eq : (del H {x}).card + 3 = H.card
  available : Available H x

/-- Every cubic deletion has the properties used in the subsequent reductions. -/
def CubicDeletion (H : System α) : Prop :=
  ∀ x, deg H x = 3 → CubicDrop H x

end PA757
