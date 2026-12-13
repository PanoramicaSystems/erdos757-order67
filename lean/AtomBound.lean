import TenDone
/- All low children needed at 22 have order ten. Only the outer induction below 17 and the proved ten rows enter.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

theorem child (he : Prior 17) (ak : Allowed K) (c : CutFree K)
    (m : K.card ≤ 14) (v : val K ≤ 31) (k : HasPair K) : Atom K := by
  suffices enough : ∀ n, ∀ H : sys, H.card = n → Allowed H → CutFree H →
      H.card ≤ 14 → val H ≤ 31 → HasPair H → Atom H from enough _ K rfl ak c m v k
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H eq ak c m v k
    have l := he.light ten_leaf 18
    rcases he.low_cases ten_leaf ak c (by omega) (by omega) (.inr k) with
      one|vec|⟨A,B,h⟩|⟨C,h⟩|⟨F,h⟩|⟨T,h⟩
    · obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp one
      have := value_single (ak.inA.1.card3 _ (Finset.mem_singleton_self e))
      omega
    · obtain ⟨x,hx,y,hy,_,_,ip⟩ := k
      refine ⟨vec,?_⟩
      exact ((ten_facts ak c vec).ten rfl _ hx _ hy ip).elim
        (fun dx => ⟨x,dx⟩) fun dy => ⟨y,dy⟩
    · have := h.price
      have := h.va
      have := h.vb
      have := h.nm
      have := (ih A.card (by omega) _ rfl h.a h.ca (by omega) (by omega) h.ya).1.edges
      have := (ih B.card (by omega) _ rfl h.b h.cb (by omega) (by omega) h.yb).1.edges
      omega
    · have := h.small
      have := h.price
      obtain ⟨x,_,dx,-⟩ := h.two
      exact ((l C h.a h.c (by omega) (by omega) (by omega)).1 _ dx).elim
    · have := h.minimum
      omega
    have := h.size
    have := h.price
    obtain ⟨x,dx⟩ := h.leaf
    exact ((l T h.a h.c (by omega) (by omega) (by omega)).1 _ dx).elim

structure Core (H : sys) : Prop where
  a : Allowed H
  c : CutFree H
  h : Atom H
  av : AllAvail H

theorem core (he : Prior 17) (p : RowPair H) (m : H.card ≤ 14) (v : val H ≤ 31) :
    Core H := ⟨p.a,p.c,child he p.a p.c m v p.pair,he.all_free p.a p.c (by omega) (by omega)⟩

def contact (H : sys) (x y : ℝ) :=
  x ≠ y ∧ Share H x y ∧ (deg H x = 1 ∨ deg H y = 1)

theorem Core.hot (h : Core H) (hx : x ∈ verts H) (hy : y ∈ verts H) (dx : deg H x ≤ 2)
    (dy : deg H y ≤ 2) (ip : Incomp H x y) : contact H x y := by
  have t := ten_facts h.a h.c h.h.1
  exact ⟨(h.av _ hx).ne_of_incomp ip,t.close (by decide) _ hx _ hy dx dy ip,
    t.ten rfl _ hx _ hy ip⟩

theorem Label.corners (c : Label H G f) (sh : Share H (f 0) x) (ne : x ≠ f 0) :
    x = f 1 ∨ x = f 2 := by
  obtain ⟨e,he,he0,hex⟩ := sh
  rw [leaf_only c.leaf c.support (by simp) he he0] at hex
  simpa [ne] using hex

def arms : List (ℕ × ℕ) := [(0,1),(0,2),(1,0),(2,0)]

theorem Label.arm (c : Label H G f) (p : contact H x y) :
    ∃ i j : ℕ, (i,j) ∈ arms ∧ x = f i ∧ y = f j := by
  rcases p with ⟨ne,sh,dx|dy⟩
  · have ex := c.uniq _ c.leaf _ (Eligible.leaf dx)
    subst x
    rcases c.corners sh ne.symm with eq|eq
    · exact ⟨0,1,by decide,rfl,eq⟩
    exact ⟨0,2,by decide,rfl,eq⟩
  have ey := c.uniq _ c.leaf _ (Eligible.leaf dy)
  subst y
  rcases c.corners sh.symm ne with eq|eq
  · exact ⟨1,0,by decide,eq,rfl⟩
  exact ⟨2,0,by decide,eq,rfl⟩

def visits : List (ℕ × ℕ × ℕ) := [(0,1,1),(0,1,2),(0,2,1),(0,2,2),(1,0,0),(2,0,0)]

theorem Label.visits (c : Label H G f) (p : contact H z x) (q : contact H z y) :
    ∃ i j k : ℕ, (i,j,k) ∈ Tables.visits ∧ z = f i ∧ x = f j ∧ y = f k := by
  obtain ⟨i,j,h,rfl,rfl⟩ := c.arm p
  obtain ⟨l,k,h',eq,rfl⟩ := c.arm q
  have hi : i < 10 := by simp [arms] at h;omega
  have hl : l < 10 := by simp [arms] at h';omega
  have := c.same hi hl eq
  subst l
  exact ⟨i,j,k,by simp [Tables.visits,arms] at *;omega,rfl,rfl,rfl⟩

#print axioms child
#print axioms Label.visits
end PA757.Review.Tables
