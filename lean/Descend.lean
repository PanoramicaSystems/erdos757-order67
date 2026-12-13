import First
/- The two induction moves and the three-atom termination.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

structure Down (H T : sys) : Prop where
  a : Allowed T
  c : CutFree T
  n : (verts T).card + 4 = (verts H).card
  m : T.card + 5 = H.card
  t : tau T + 2 = tau H
  v : val T ≤ val H - 1

structure OppositeStep (H T : sys) : Prop where
  a : Allowed T
  c : CutFree T
  n : (verts T).card + 3 = (verts H).card
  m : T.card + 6 = H.card
  t : tau T + 2 = tau H
  v : val T ≤ val H + 20

theorem Target.nine_at_29 (t : Target H) (v : Vector H 29 23 12) : val H = 9 := by
  rw [val_eq,v.verts,v.edges,v.cover,t.at29 v]
  decide

namespace Challenge
variable (h : Challenge H M)
include h

theorem down (d : Down H T) (step : Vector H 21 18 9 → Seventeen T → ¬ Guard21) : False := by
  obtain ⟨a,c,n,m,t,v⟩ := d
  have vs := h.v
  have ss := h.s
  have g := h.ih T a c (by omega) (by omega) (by unfold S Num.s Num.z at ss ⊢;omega)
  have := h.less
  have := g.pos
  have gform : Shape T := by
    rcases g.form with ⟨n,m,_⟩|form
    · omega
    exact form
  obtain ⟨k,q,lk,lq,eq⟩ := gform
  have eq' : Num.shape ((verts H).card-4) (H.card-5) (tau H-2) k q := by
    rw [show ((verts H).card:ℤ)-4 = (verts T).card by omega,
      show (H.card:ℤ)-5 = T.card by omega,show (tau H:ℤ)-2 = tau T by omega]
    exact eq
  obtain ⟨shape,_,h29,-⟩ := Num.shifted eq'
  apply h.fail
  refine ⟨by omega,.inr ⟨k,q+1,lk,by omega,shape⟩,?_,?_,
    fun ve => by have := ve.verts;unfold Num.shape at eq;omega,
    fun ve => step ve ⟨a,c,by obtain ⟨_,_,_⟩ := ve; exact ⟨by omega,by omega,by omega⟩⟩⟩
  · rintro ⟨n',m',t'⟩
    have := h29 (by omega) (by omega)
    omega
  rintro ⟨n',m',t'⟩
  have := g.nine_at_29 ⟨by omega,by omega,by omega⟩
  omega

theorem end33 (vec : Vector H 33 28 14) (v : 8 < val H) : False := by
  apply h.fail
  refine ⟨by omega,.inr ⟨3,1,by decide,by decide,?_⟩,
    fun ve => by have := ve.verts;have := vec.verts;omega,fun _ => v,
    fun ve => by have := ve.verts;have := vec.verts;omega,
    fun ve => by have := ve.verts;have := vec.verts;omega⟩
  unfold Num.shape
  rw [vec.verts,vec.edges,vec.cover]
  decide

theorem all_low (j : J H = (lowPts H).card) (op : OppositeStep H T) : False := by
  have hc := h.count
  have hn := h.less
  have hj := J_nbd_five h.a.inA h.clear.1
  have ss := h.s
  have hh : val H = S H := by
    rw [val_z]
    unfold S Num.s
    omega
  have neg : S H ≤ -3 := by
    unfold S Num.s at ss ⊢
    omega
  obtain ⟨a,c,n,m,t,v⟩ := op
  have price : S T = S H := by unfold S Num.s Num.z;omega
  have hyp := h.ih T a c (by omega) (by omega) (by omega)
  have form : Shape T := by
    rcases hyp.form with ⟨n',m',_⟩|form
    · omega
    exact form
  obtain ⟨k,q,lk,lq,eq⟩ := form
  apply Num.last_exception (n:=(verts H).card) (m:=H.card) (t:=tau H) (F':=val T)
    lk lq (by omega) (by omega) _ ss hyp.pos (show val T ≤ S H + 20 by omega)
  · intro n' m' t'
    exact hyp.at33 ⟨by omega,by omega,by omega⟩
  rw [show ((verts H).card:ℤ)-3 = (verts T).card by omega,
    show (H.card:ℤ)-6 = T.card by omega,show (tau H:ℤ)-2 = tau T by omega]
  exact eq

end Challenge
#print axioms Challenge.down
#print axioms Challenge.all_low
end PA757.Review.Psi
