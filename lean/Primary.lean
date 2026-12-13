import AvoidFork
/- Primary induction through 29. The order-ten census input is explicit.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

def LeafCases (K : sys) := Vector K 10 7 4 ∨ (∃ A B, Binary K A B) ∨ (∃ H, DoubleLeaf K H) ∨
  (∃ F, Ternary K F) ∨ (∃ T, Unary K T)

theorem Light.leaf_cases (l : Light M N) (he : Prior M) (a : Allowed K) (c : CutFree K)
    (m : K.card ≤ M) (n : K.card ≤ N) (v : val K ≤ 52)
    (edge : ({u,x,y}:link) ∈ K) (du : deg K u = 1) (dx : deg K x = 2)
    (dy : deg K y = 2) : LeafCases K := by
  obtain ⟨R,I,d,s⟩ := l.support he a c m n (by omega) edge du dx dy
  rcases s.resolve l he m n v with h|⟨h3,g,hf⟩
  · exact .inr (.inl h)
  by_cases all : ∀ z ∈ I, deg R z = 1
  · exact .inl (s.star_case l he m n v h3 hf all)
  obtain ⟨p,q,z,eq,dp,aim⟩ := select_mark s.a s.sub g h3 hf all
  obtain ⟨T,D,b,w,h⟩ := s.post l he m n v g h3 eq dp aim
  rcases h.loc with ct|cross
  · refine .inr (.inr ?_)
    by_cases cf : CutFree T
    · exact .inr (.inr ⟨T,h.free_case cf⟩)
    obtain ⟨F,W,f⟩ := h.cut_case l he m n v ct cf
    have := h.small
    by_cases two : W.card = 2
    · exact .inl (f.small l (by omega) (by omega) h two)
    exact .inr (.inl ⟨F,f.large l (by omega) (by omega) h two⟩)
  exact .inl (h.across l he m n v cross)

theorem Ternary.minimum (h : Ternary K F) : 37 ≤ val K := by
  have hs := Finset.sum_le_sum (s:=comps F) (f:=fun _ => (25:ℤ)) h.pay
  rw [Finset.sum_const,nsmul_eq_mul,h.three] at hs
  have := h.price
  omega

theorem leaf_triple (a : InA K) (du : deg K u = 1) :
    ∃ x y, ({u,x,y}:link) ∈ K ∧ u ≠ x ∧ u ≠ y ∧ x ≠ y := by
  obtain ⟨e,he,hu⟩ := in_verts_iff.mp (mem_verts_of_deg_pos (show 0 < deg K u by omega))
  obtain ⟨x,y,ux,uy,xy,eq⟩ := exists_eq_triple (a.1.card3 e he) hu
  exact ⟨x,y,eq ▸ he,ux,uy,xy⟩

theorem Light.atom (l : Light M N) (he : Prior M) (a : Allowed K) (c : CutFree K)
    (m : K.card ≤ M) (n : K.card ≤ N) (v : val K ≤ 29) (du : deg K u = 1) :
    Atom K := by
  obtain ⟨x,y,edge,ux,uy,-⟩ := leaf_triple a.inA du
  have dx := l.corner he a c m n v edge (by simp) (by simp) ux du
  have dy := l.corner he a c m n v edge (by simp) (by simp) uy du
  rcases l.leaf_cases he a c m n (by omega) edge du dx dy with
    vec|⟨A,B,h⟩|⟨H,h⟩|⟨F,h⟩|⟨T,h⟩
  · exact ⟨vec,u,du⟩
  · have := h.va
    have := h.vb
    have := h.price
    omega
  · obtain ⟨w,_,dw,-⟩ := h.two
    have := h.price
    have := h.small
    exact ((l H h.a h.c (by omega) (by omega) (by omega)).1 w dw).elim
  · have := h.minimum
    omega
  obtain ⟨w,dw⟩ := h.leaf
  have := h.size
  have := h.price
  exact ((l T h.a h.c (by omega) (by omega) (by omega)).1 w dw).elim

def TenLeaf := ∀ H, Allowed H → CutFree H → Atom H → UniqueLeaf H

theorem UniqueLeaf.max (h : UniqueLeaf H) (dx : deg H x = 1) : J H = 1 := by
  obtain ⟨X,p,eq⟩ := best H
  have hl := (Eligible.leaf dx).one
  have sub : X ⊆ {x} := fun y hy => Finset.mem_singleton.mpr (h x dx y (p.yes y hy))
  have := Finset.card_le_card sub
  rw [Finset.card_singleton] at this
  omega

theorem TenLeaf.val (ten : TenLeaf) (a : Allowed H) (c : CutFree H) (h : Atom H) :
    Psi.val H = 25 := by
  obtain ⟨u,du⟩ := h.2
  rw [val_eq,h.1.verts,h.1.edges,h.1.cover,(ten H a c h).max du]
  decide

theorem Light.next_clear (l : Light M N) (he : Prior M) (ten : TenLeaf) (a : Allowed H)
    (c : CutFree H) (m : H.card ≤ M) (n : H.card ≤ N) (v : val H ≤ 24) : Clear H := by
  have no : ∀ x, deg H x ≠ 1 := by
    intro x dx
    have := ten.val a c (l.atom he a c m n (by omega) dx)
    omega
  refine ⟨no,?_⟩
  intro x hx y hy
  have := no x
  have := no y
  have := one_le_deg hx
  have := one_le_deg hy
  exact l.compatible he a c m n (by omega) hx hy (by omega)

theorem Prior.light (he : Prior M) (ten : TenLeaf) (j : ℕ) : Light M j := by
  induction j with
  | zero => intro H _ _ _ n; omega
  | succ j ih =>
    intro H a c m n v
    exact ih.next_clear he ten a c m (by omega) v

theorem Prior.atom (he : Prior M) (ten : TenLeaf) (a : Allowed H) (c : CutFree H)
    (m : H.card ≤ M) (v : val H ≤ 29) (du : deg H u = 1) : Atom H :=
  (he.light ten M).atom he a c m m v du

#print axioms Prior.light
#print axioms Prior.atom
end PA757.Review.Psi
