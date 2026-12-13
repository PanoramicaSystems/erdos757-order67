import GridSeventeen
import Grid17All
/- All finite inputs discharged except for the 21-point exclusion.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

theorem facts17 (a : Admissible H) (c : Connected H) (b : slack H = 0)
    (n : (verts H).card = 17) : Facts H 17 := by
  have cf := cut_free a.ha a.hs (by omega) c
  have l := little_tight a c b n.le
  unfold little at l
  have v : Vector H 17 13 7 := ⟨n,by omega,by unfold slack at b;omega⟩
  have s : Instance H 17 13 7 := ⟨a.ha,cf,v.verts.ge,v.edges.symm,v.cover.ge,by omega⟩
  have h : Shown cell17_Rows H := by
    by_cases d : Subcubic H
    · have al := Allowed.of_connected a.ha d (noncubic_of_sparse a.ha a.hs c.1) c
      exact certify.sound s plain_verified (plain_charts (rooted17 al cf v))
    obtain ⟨x,dx⟩ := high_of_not_subcubic a (by omega) d
    exact certify.sound s raised_verified (raised17 a c b n dx)
  obtain ⟨G,hg,u⟩ := h
  exact cell17_done hg _ v u

theorem small_checked : SmallInput := by
  intro H a c b n
  rcases n with n|n
  · have t := ten_tight a c b n
    have u := (t.leaf (by decide)).2
    refine ⟨t.pqr (by decide),t.p32 (by decide),by intro eq;omega,?_⟩
    intro _
    apply Finset.card_le_one.mpr
    intro p hp q hq
    exact u q (Finset.mem_filter.mp hq).2 p (Eligible.leaf (Finset.mem_filter.mp hp).2)
  have t := facts17 a c b n
  exact ⟨t.pqr (by decide),t.p32 (by decide),fun _ => t.none rfl,by intro eq;omega⟩

theorem exact67_of_21 (h : No21Input) : Chain.Exact 67 38 :=
  exact67_of_finite local_checked h small_checked

#print axioms small_checked
#print axioms exact67_of_21
#check @exact67_of_21
end PA757.Review.Tables
