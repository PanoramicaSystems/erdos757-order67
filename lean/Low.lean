module

public import Crossed
public import LowCubic

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
The small-excess induction through order M, with the zero-value leaf step
as a separate premise.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] [Infinite α] {M L : ℕ}

theorem Low.cubicCorner (hl : Low α M L) (he : Earlier α M) : CornerLaw α M L := by
  intro H ha hc hm hn hu e he' x v y hx hv hy hxy hvy dx dv
  obtain ⟨A,B,p,q,r,s,h⟩ := he.crossed hl ha hc hm hn (by omega) he' hx hv hy hxy hvy dx dv
  exact h.low_corner (hl.terminalInheritance he) hl he ha hc hm hn hu dx dv

theorem Low.smallTools (hl : Low α M L) (he : Earlier α M) : SmallTools α M L where
  inheritTerm := hl.terminalInheritance he
  cubicCorner := hl.cubicCorner he
  adj ha hc hm hn hu := hl.adj_two he (hl.cubicCorner he) ha hc hm hn hu
  noSquare ha hc hm hn hu := hl.noSquare he (hl.cubicCorner he) ha hc hm hn hu

theorem Earlier.low_until (he : Earlier α M) (hz : ZeroStep α M) (hm : L ≤ M+1) :
    Low α M L := by
  induction L with
  | zero =>
    intro H _ _ h
    omega
  | succ L ih =>
    have hl : Low α M L := ih (by omega)
    intro H ha hc hn
    by_cases hlt : H.card < L
    · exact hl ha hc hlt
    have hp := hl.partial he ha hc (by omega) (by omega)
    exact hp.finish (hz hl (hl.smallTools he) ha hc (by omega) (by omega) hp)

/-- All six small-excess assertions are available at every order ≤ M. -/
theorem Earlier.low (he : Earlier α M) (hz : ZeroStep α M) : Low α M (M+1) :=
  he.low_until hz le_rfl

end PA757
