import Frame
namespace Descent
open Liu757 OpenProblemsLab.HY

structure Window (H : Fam) where
  A : ℕ → Fam
  L : Pts
  S : Pts
  b : ℕ
  c : ℕ
  d : ℕ
  v : ℕ
  w : ℕ
  y : ℕ
  z : ℕ
  G : Fam
  frame : Frame A L S
  shape : H = A b ∪ insert {b,c,v} (insert {c,d,w} (insert {d,y,z} G))
  gap : (verts G).card = G.card + 2
  nd : [b,c,d,v,w,y,z].Nodup
  fresh : Disjoint L (insert b (insert c (insert d (verts G))))
  gone : Disjoint {b,c,d} (verts G)
  bounds : S ⊆ verts G
  side : Disjoint S {v,w}
  leaves : ∀ x ∈ insert v (insert w S), deg G x = 1
  live : deg (del G {y}) v = 1
  high : 2 ≤ deg G y
  last : z ∈ verts G

def Start (R : Fam) (b : ℕ) (S : Pts) : Prop :=
  (verts R).card = R.card + 2 ∧
  (∀ x ∈ insert b S, deg R x = 1) ∧
  (∀ e ∈ R, b ∈ e → ∀ c ∈ e, c ≠ b → deg R c = 2 ∧
   ∀ f ∈ R, c ∈ f → f ≠ e → ∀ d ∈ f, d ≠ c → deg R d = 2)
end Descent
