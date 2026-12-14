/- Private experimental modification. Unbounded induction trial. -/
import SwapBack
/- The altered pair of small components gives a complete finite list, with no assumption about the sides of the outer marks.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {A B H K L R D : sys} {s t : Mini} {f g : ℕ → ℝ} {k l m n : ℕ}
  {u v w i j a b p q x y z : ℝ} {e r I : link} {d : ℝ → ℕ}

theorem swap_model (res : Residual20 K)
    (ct : CornerCut K R {u,v,w} {v,i,a} {w,j,b})
    (four : ({i,a,j,b}:link).card = 4)
    (h : Divided R L D B {i,a,j,b} i j p q (remark K R 0))
    (cap : cost L (pins (insert p ({i,a,j,b}:link))) ≤ 172)
    (left : RowPair D) (right : RowPair B) (sizes : EightTen D B) :
    Shown swap20List K := by
  have small : R.card = 12 := by
    have t := Finset.card_sdiff_add_card_eq_card ct.sub.1
    have r : ({({u,v,w}:link),{v,i,a},{w,j,b}}:sys).card = 3 :=
      Finset.card_eq_three.mpr ⟨_,_,_,ct.distinct.1,ct.distinct.2.1,ct.distinct.2.2,rfl⟩
    rw [ct.lost,r,res.v.edges] at t
    omega
  have he : Prior 68 := no_challenge.outer local_checked
  obtain ⟨s,t,f,g,c⟩ := readBoth left right sizes
  obtain ⟨x,hx,xb⟩ := h.other
  obtain ⟨k,hk,sk,rfl⟩ := c.left.hub h.inq (by rw [h.q_leaf]; decide) h.iq
    (h.low_for h.hd (Finset.mem_insert_of_mem h.left))
    (h.no_both_d he (by omega) (by omega) h.left)
  obtain ⟨l,hl,sl,rfl⟩ := c.right.hub h.inp (h.low_for h.hb (Finset.mem_insert_self _ _)) xb
    (h.low_for h.hb (Finset.mem_insert_of_mem hx)) (h.no_both_b he (by omega) (by omega) hx)
  obtain ⟨m,n,mn,sm,sn,mi,nj⟩ := c.left.poles left.a.inA sk h.q_leaf h.inD
  obtain ⟨o,ho,oa⟩ := c.name v w sk sl (half_bad h cap small (x:=a) (by simp))
  obtain ⟨r,hr,rb⟩ := c.name v w sk sl (half_bad h cap small (x:=b) (by simp))
  exact c.swap_back ct (four_distinct four) h hk sk hl sl mn sm sn mi nj ho oa hr rb

#print axioms swap_model
end PA757.Review.Tables
