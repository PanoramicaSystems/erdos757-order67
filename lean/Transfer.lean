import WingEnd
/- The shared (−3,−6,−2) calculations for Subcubic §§4–5.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

structure Transfer (H R : sys) (M : ℕ) : Prop where
  base : Challenge H M
  n : (verts R).card + 3 = (verts H).card
  edges : R.card + 6 = H.card
  cover : tau R + 2 = tau H

namespace Transfer
variable (h : Transfer H R M)
include h

theorem margin : R.card + 6 ≤ M := h.edges.trans_le h.base.m
theorem no_leaf (a : Allowed R) (c : CutFree R) (v : val R ≤ 37) (dx : deg R x = 1) : False := by
  have m := h.margin
  have l := h.base.prior.table h.base.i a c (by omega) (by omega) (.inl ⟨x,dx⟩)
  have n := h.n
  have t := h.cover
  have e := h.edges
  have := h.base.less
  have hs := h.base.s
  unfold S Num.s Num.z at hs
  rcases l.two (by omega) with l|l <;> obtain ⟨nn,mm,tt⟩ := l.1 <;> omega

theorem no_three (w : ThreeWay R m F) (a : Allowed R) (l : LowMarks R m)
    (pr : cost R m ≤ val H + 155) : False := by
  obtain ⟨nn,mm,tt⟩ := w.tens h.base.prior h.base.i (by have := h.margin;omega) l a
  have := w.total
  have := h.n
  have := h.edges
  have := h.cover
  exact h.base.end33 ⟨by omega,by omega,by omega⟩ (by omega)

theorem good (p : FiveReq R m z e f) (pr : cost R m ≤ val H + 155) (c : Connected R) :
    OppositeStep H R ∧ (∀ x, deg R x ≠ 1) := by
  have := h.margin
  have := h.base.v
  have cf : CutFree R := by
    by_contra no
    obtain ⟨F,w⟩ := p.split h.base.light h.base.prior (by omega) (by omega) (by omega) c no
    exact h.no_three w p.a p.lm pr
  rw [cost_eq,p.w] at pr
  exact ⟨⟨p.a,cf,h.n,h.edges,h.cover,by omega⟩,fun _ dx => h.no_leaf p.a cf (by omega) dx⟩

theorem two (s : Sides R A B) :
    (verts A).card + (verts B).card + 3 = (verts H).card ∧
    A.card + B.card + 6 = H.card ∧ tau A + tau B + 2 = tau H := by
  rw [← s.n,← s.m,← s.t]
  exact ⟨h.n,h.edges,h.cover⟩

theorem both_large (l : RowPair A) (r : RowPair B) (s : Sides R A B) :
    A.card ≠ 1 ∨ B.card ≠ 1 := by
  by_contra! one
  obtain ⟨e,eq⟩ := Finset.card_eq_one.mp one.1
  obtain ⟨f,eq'⟩ := Finset.card_eq_one.mp one.2
  have e3 := l.a.inA.1.card3 e (by rw [eq];simp)
  have f3 := r.a.inA.1.card3 f (by rw [eq'];simp)
  have n := (h.two s).1
  rw [eq,eq',verts_singleton,verts_singleton,e3,f3] at n
  have := h.base.large
  omega

theorem no_mid33 (s : Sides R A B) (mid : MidRow A) (low : LowThree B)
    (cost : val A + val B ≤ val H + 110)
    (strict : Vector B 10 7 4 → J H ≤ J A + J B)
    (v : Vector H 33 28 14) : 8 < val H := by
  obtain ⟨n,me,t⟩ := h.two s
  obtain ⟨nn,mm,tt⟩ := v
  rcases low with l|l|l
  · have := l.min
    have := strict l.1
    have big : val A + val B ≤ val H + 108 := by
      rw [val_eq,val_eq,val_eq]
      omega
    have := l.1.verts
    rcases mid with ⟨w,_⟩|⟨w,_⟩|⟨w,_⟩ <;> have := w.verts <;> omega
  · have := l.min
    have := mid.min
    omega
  have := l.1.verts
  rcases mid with ⟨w,_⟩|⟨w,_⟩|⟨w,_⟩ <;> have := w.verts <;> omega

theorem medium (s : Sides R A B) (mid : MidRow A) (low : LowThree B)
    (cost : val A + val B ≤ val H + 110)
    (strict : Vector B 10 7 4 → J H ≤ J A + J B)
    (last : Vector H 21 18 9 → EightTen A B → ¬ Guard21) : False := by
  have h33 := h.no_mid33 s mid low cost strict
  have minA := mid.min
  have minB : 25 ≤ val B := by
    rcases low with l|l|l <;> have := l.min <;> omega
  obtain ⟨n,me,t⟩ := h.two s
  have result : ∃ k : ℤ, 2 ≤ k ∧ Num.shape (verts H).card H.card (tau H) k 1 := by
    have ma : ∃ k : ℤ, 1 ≤ k ∧ ((verts A).card : ℤ) = 12*k - 4 ∧
        (A.card : ℤ) = 10*k - 5 ∧ (tau A : ℤ) = 5*k - 2 := by
      rcases mid with ⟨⟨n,m,t⟩,_⟩|⟨⟨n,m,t⟩,_⟩|⟨⟨n,m,t⟩,_⟩
      · exact ⟨1,by omega⟩
      · exact ⟨2,by omega⟩
      exact ⟨3,by omega⟩
    have lb : ∃ k : ℤ, 1 ≤ k ∧ Lshape B k 0 := by
      unfold Lshape
      rcases low with ⟨⟨n,m,t⟩,_⟩|⟨⟨n,m,t⟩,_⟩|⟨⟨n,m,t⟩,_⟩
      · exact ⟨1,by omega⟩
      · exact ⟨2,by omega⟩
      exact ⟨3,by omega⟩
    obtain ⟨i,hi,mA⟩ := ma
    obtain ⟨j,hj,mB⟩ := lb
    unfold Lshape at mB
    exact ⟨i+j,by omega,by unfold Num.shape;omega⟩
  obtain ⟨k,hk,shape⟩ := result
  apply h.base.fail
  refine ⟨by omega,.inr ⟨k,1,hk,by decide,shape⟩,?_,h33,
    fun ve => by have := ve.verts;unfold Num.shape at shape;omega,?_⟩
  case refine_2 =>
    intro ve
    have := ve.verts
    apply last ve
    left
    rcases mid with l|l|l <;> have := l.1.verts <;>
      rcases low with r|r|r <;> have := r.1.verts
    · exact ⟨l.1,r.1⟩
    all_goals omega
  rintro ⟨nn,mm,tt⟩
  unfold Num.shape at shape
  omega

theorem regular (s : Sides R A B) (l : RowPair A) (r : RowPair B)
    (cost : val A + val B ≤ val H + 110)
    (strict : Vector B 10 7 4 → J H ≤ J A + J B)
    (last : Vector H 21 18 9 → EightTen A B → ¬ Guard21) : Regular A M := by
  have := r.min
  have := h.base.v
  have := h.margin
  have := s.smaller
  have := s.rev.smaller
  refine ⟨⟨l.a,l.c,by omega,by omega⟩,?_⟩
  intro mid
  have := mid.min
  have row := h.base.prior.table h.base.i r.a r.c (by omega) (by omega) (.inr r.pair)
  exact h.medium s mid (row.three (by omega)) cost strict last
end Transfer
#print axioms Transfer.good
#print axioms Transfer.regular
end PA757.Review.Psi
