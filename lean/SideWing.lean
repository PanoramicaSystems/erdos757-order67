import IslandEnd
/- Interface for the medium range. The configuration follows OppositeWing.lean.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

structure Firm (A : sys) : Prop where
  regular : ∃ M, Prior M ∧ LocalInput ∧ Regular A M

namespace Firm
variable (h : Firm A)
include h

theorem allowed : Allowed A := by obtain ⟨_,_,_,k⟩ := h.regular;exact k.a
theorem free : CutFree A := by obtain ⟨_,_,_,k⟩ := h.regular;exact k.c
theorem avail : AllAvail A := by obtain ⟨_,he,_,k⟩ := h.regular;exact k.avail he
theorem corner (hne : A.card ≠ 1) (he : e ∈ A) (hr : r ∈ e) (hp : p ∈ e)
    (hrp : r ≠ p) (dr : deg A r = 1) (dp : deg A p ≤ 2) : deg A p = 2 :=
  le_antisymm dp (leaf_corners h.allowed.inA h.free he hr hp hrp dr hne)
theorem outside (hne : A.card ≠ 1) (he : e ∈ A) (hr : r ∈ e) (hp : p ∈ e)
    (hrp : r ≠ p) (dr : deg A r = 1) (dp : deg A p ≤ 2)
    (hz : z ∈ verts A) (dz : deg A z ≤ 2) (hnz : z ∉ e) : ¬ Incomp A p z := by
  obtain ⟨_,ear,i,k⟩ := h.regular
  exact k.corner_ok ear i he hr hp dr (h.corner hne he hr hp hrp dr dp) hz dz hnz
theorem avoids (hne : A.card ≠ 1) (he : e ∈ A) (hr : r ∈ e) (hp : p ∈ e)
    (hrp : r ≠ p) (dr : deg A r = 1) (dp : deg A p ≤ 2)
    (hz : z ∈ verts A) (dz : deg A z ≤ 2) (hnz : z ∉ e) : ¬ Incomp A r z := by
  obtain ⟨_,ear,i,k⟩ := h.regular
  exact k.leaf_ok ear i he hr hp dr (h.corner hne he hr hp hrp dr dp) hz dz hnz
theorem squares (hp : p ∈ verts A) (hq : q ∈ verts A) (hr : r ∈ verts A) (hs : s ∈ verts A)
    (dp : deg A p ≤ 2) (dq : deg A q ≤ 2) (dr : deg A r ≤ 2) (ds : deg A s ≤ 2)
    (pq : p ≠ q) (rs : r ≠ s)
    (ipr : Incomp A p r) (ips : Incomp A p s) (iqr : Incomp A q r) (iqs : Incomp A q s) :
    False := by
  obtain ⟨_,ear,i,k⟩ := h.regular
  rcases k.cross_pair ear i hp hq hr hs dp dq dr ds pq rs with no|no|no|no
  · exact no ipr
  · exact no ips
  · exact no iqr
  exact no iqs
theorem partners (hx : x ∈ verts A) (hp : p ∈ verts A) (hq : q ∈ verts A)
    (dx : deg A x ≤ 2) (dp : deg A p ≤ 2) (dq : deg A q ≤ 2)
    (pq : p ≠ q) (ip : Incomp A x p) (iq : Incomp A x q) :
    deg A x = 1 ∧ ({x,p,q}:link) ∈ A := by
  obtain ⟨_,ear,i,k⟩ := h.regular
  exact k.two_partners ear i hx hp hq dx dp dq pq ip iq

end Firm
structure Paired (H : sys) (v a b c : ℝ) (A B : sys) (p q r s : ℝ) : Prop where
  ha : Allowed H
  da : deg H a = 3
  noac : ∀ e ∈ H, a ∈ e → c ∉ e
  star : Star3 H a v b p r q s
  ne : A ≠ B
  components : comps (del H {a,c}) = {A,B}
  drop : tau H = tau (del H {a,c}) + 2
  left : Firm A
  right : Firm B
  sum : A.card ≠ 1 ∨ B.card ≠ 1
  edge : ({b,p,q} : link) ∈ A
  leaf : deg A b = 1
  dp : deg A p ≤ 2
  dq : deg A q ≤ 2
  dr : deg B r ≤ 2
  ds : deg B s ≤ 2
  rB : r ∈ verts B
  sB : s ∈ verts B
  irs : Incomp B r s

#print axioms Firm.avoids
end PA757.Review.Psi
