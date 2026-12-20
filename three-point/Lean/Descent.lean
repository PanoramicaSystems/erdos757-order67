import Base
import Origins
import Extract
import Reduce

/-!
# The descent at arbitrary depth

The input is a tight host of the shape built in the report with six
designated leaves. It suffices to control the neighbours of one pair.
The output is an actual smaller connected tight family with a split.
The two Liu inputs are displayed here and discharged in Verified.lean.
-/

namespace Descent
open Liu757 OpenProblemsLab.HY

/-- First use the frame of the four-edge pencil. The number of extension
steps is unrestricted. At each step the lower family loses an edge. -/
theorem pencil_descent (bound : Bound) (prop4 : PropFour ℕ)
    {H B : Fam} {h k j i x y z : ℕ}
    (shape : H = pencil h k j i x y z ∪ B)
    (nd : [h,k,j,i,x,y,z].Nodup) (fresh : Disjoint {h,k,j,i} (verts B))
    (st : Start B x {y,z}) (hq : InQ H)
    (gap : (verts H).card = H.card + 2)
    (tight : 3 * (verts H).card + H.card = 9 * τ H)
    (big : 24 ≤ (verts H).card) : Smaller H := by
  have hn : [h,k,j,i,y,z].Nodup := by simp at nd ⊢; tauto
  have bs : x ∉ ({y,z} : Pts) := by simp at nd ⊢; tauto
  obtain ⟨p⟩ := extract_window hq (pencil_frame hn) shape fresh bs st
  exact Window.descend bound prop4 hq gap tight big p

/-- In the notation of the report, B consists of R and the three arm
edges. The hypotheses mention neither a preferred path nor a block. -/
theorem six_leaf_descent (bound : Bound) (prop4 : PropFour ℕ)
    {H R : Fam} {h k j i x y z u v a b c d : ℕ}
    (shape : H = pencil h k j i x y z ∪ arms R x y z u v a b c d)
    (nd : [h,k,j,i,x,y,z].Nodup) (fresh : Disjoint {h,k,j,i,x,y,z} (verts R))
    (old : [u,v,a,b,c,d].Nodup)
    (leaves : ∀ l ∈ ({u,v,a,b,c,d} : Pts), deg R l = 1)
    (nbrs : ∀ l ∈ ({u,v} : Pts), ∀ e ∈ R, l ∈ e → ∀ q ∈ e, q ≠ l → deg R q = 2)
    (rgap : (verts R).card = R.card + 2)
    (hq : InQ H) (gap : (verts H).card = H.card + 2)
    (tight : 3 * (verts H).card + H.card = 9 * τ H)
    (big : 24 ≤ (verts H).card) : Smaller H := by
  have tips : [x,y,z].Nodup := by simp at nd ⊢; tauto
  have ft : Disjoint ({x,y,z} : Pts) (verts R) := by simp at fresh ⊢; tauto
  have st := arms_start rgap leaves old tips ft nbrs
  refine pencil_descent bound prop4 shape nd ?_ st hq gap tight big
  rw [arms_verts leaves]
  simp at nd fresh ⊢
  grind

end Descent
#print axioms Descent.six_leaf_descent
