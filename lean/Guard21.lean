import Medium
/- Four models of a cut-free cubic deletion at the 21-point boundary.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

def EightTen (A B : sys) :=
  (Vector A 8 5 3 ∧ Vector B 10 7 4) ∨ (Vector A 10 7 4 ∧ Vector B 8 5 3)
theorem EightTen.rev (h : EightTen A B) : EightTen B A :=
  h.elim (fun p => .inr p.symm) (fun p => .inl p.symm)

structure Seventeen (A : sys) : Prop where
  a : Allowed A
  c : CutFree A
  v : Vector A 17 13 7

structure Residual20 (K : sys) : Prop where
  a : Allowed K
  c : CutFree K
  v : Vector K 20 15 8
  unmet : ∃ H D m x, InA H ∧ K ⊆ H ∧ x ∉ verts K ∧ (∀ e ∈ D, insert x e ∈ H) ∧ Trio K D m

inductive Trace20 (K : sys) : Prop
  | direct {R A B : sys} {a v z : ℝ} {e f : link}
      (sub : R ⊆ K) (lost : verts K \ verts R = {a,v}) (dv : deg K v = 1)
      (k : FiveSides R A B (remark K R 0) z e f) (sp : Spans A B f)
      (eq : linkDemands K R = FiveList z e f)
      (l : RowPair A) (r : RowPair B) (vec : EightTen A B)
  | swap {R L D B : sys} {u v w i a j b p q : ℝ}
      (ct : CornerCut K R {u,v,w} {v,i,a} {w,j,b}) (four : ({i,a,j,b}:link).card = 4)
      (side : Divided R L D B {i,a,j,b} i j p q (remark K R 0))
      (cap : cost L (pins (insert p ({i,a,j,b}:link))) ≤ 172)
      (l : RowPair D) (r : RowPair B) (vec : EightTen D B)
  | push {F : sys} {v a b : ℝ} {e f g : link}
      (ct : CornerCut K F {v,a,b} f g) (af : a ∈ f) (bg : b ∈ g)
      (sh : Shed K F {v,a,b} (anchors F (remark K F 0)) (remark K F 0))
      (new : e ∉ F) (hv : verts (insert e F) = verts F)
      (w : Seventeen (insert e F))
  | arc {R : sys} {w p t u v x y a b : ℝ}
      (hw : w ∉ verts R) (size : R.card = 11)
      (s : Seventeen (insert {p,t,w} (insert {u,v,w} R)))
      (eq : K = insert {x,a,t} (insert {y,a,b} (insert {x,y,p} (insert {x,u,v} R))))

structure Guard21 : Prop where
  serve : ∀ A, Seventeen A → P32 A
  exclude : ∀ K, Residual20 K → Trace20 K → False

#print axioms EightTen.rev
end PA757.Review.Psi
