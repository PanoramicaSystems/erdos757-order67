module

public import CycleSquare

/-! Pan Arabica Systems. The six consecutive labels and their four core triples. -/
@[expose] public section
open E757
namespace PA757.Cycles
variable {α : Type*} [DecidableEq α] {H : System α}
  {x y z w u v a b c d p q r t : α} {e f g : Finset α}

/-- If r,x,y,z,w is a segment and xyz is an edge, taking one more
label t at r completes a six-cycle. -/
structure Hex (H : System α) (t r x y z w : α) : Prop where
  tr : Next H t r
  rx : Next H r x
  xy : Next H x y
  yz : Next H y z
  zw : Next H z w
  wt : Next H w t
  xyz : {x,y,z} ∈ H
  yrw : {y,r,w} ∈ H
  trx : {t,r,x} ∈ H
  twz : {t,w,z} ∈ H

theorem Frame.hex_closure (s : Frame H) (sq : Square H)
    (tr : Next H t r) (rx : Next H r x) (xy : Next H x y) (yz : Next H y z)
    (_zw : Next H z w) (h : {x,y,z} ∈ H) (h' : {y,r,w} ∈ H)
    (h'' : {t,r,x} ∈ H) : Next H w t := by
  obtain ⟨v,tv,rv⟩ := s.advance tr.rev
  obtain ⟨_,e,he,hre,hve⟩ := adj_iff_incident.mp (sq tr.rev tv rv)
  have tx := (triple_ne s.L h'').2.1
  have ty : t ≠ y := by
    rintro rfl
    exact s.no_triangle rx.rev xy tr.rev
  have tz : t ≠ z := by
    intro htz
    have e' : {r,x,z} ∈ H := by rw [← htz]; exact mem_of_perm h'' (by intro; tauto)
    exact s.beside (show {x,z,y} ∈ H from mem_of_perm h (by intro; tauto))
      (triple_ne s.L h').1.symm e'
  have yv : y ≠ v := by
    rintro rfl
    exact (s.only_next xy.rev yz (triple_ne s.L h).2.1 tv.rev).elim tx tz
  have xv : x ≠ v := by
    rintro rfl
    exact s.no_triangle tr.rev rx tv
  have key : ({y,r,w} : Finset α) ≠ {t,r,x} := by
    intro hq
    have hm : y ∈ ({t,r,x} : Finset α) := by rw [← hq]; simp
    simp [ty.symm,(triple_ne s.L h').1,xy.ne.symm] at hm
  obtain ⟨a,b,o⟩ := rx.outer
  rcases eq_of_three_of_deg (s.sd r) o.edge h' h'' (by simp) (by simp) (by simp)
    (o.not_core xy.dy (triple_ne s.L h').1.symm (by simp))
    (o.not_core rx.dy rx.ne (by simp)) key he hre with k|k|k
  · exact (o.not_core tv.dy rv hve k.symm).elim
  · rw [k] at hve
    simp [yv.symm,rv.symm] at hve
    exact hve ▸ tv.rev
  · rw [k] at hve
    simp [tv.ne.symm,rv.symm,xv.symm] at hve

theorem Frame.hex (s : Frame H) (sq : Square H) :
    ∃ t r x y z w, Hex H t r x y z w := by
  obtain ⟨x,y,z,xy,yz,h⟩ := s.center sq
  obtain ⟨r,xr,yr⟩ := s.advance xy.rev
  obtain ⟨w,zw,yw⟩ := s.advance yz
  have rx := xr.rev
  have h' := s.extend_center sq h rx xy yz zw yr.symm yw
  obtain ⟨t,rt,xt⟩ := s.advance xr
  have tr := rt.rev
  have rz : r ≠ z := by
    rintro rfl
    exact s.no_triangle xr xy yz.rev
  have h'' := (s.block4 sq tr rx xy xt.symm yr.symm).resolve_right (s.beside h rz)
  have wt := s.hex_closure sq tr rx xy yz zw h h' h''
  have tz : t ≠ z := by
    intro htz
    have e : {r,x,z} ∈ H := by rw [← htz]; exact mem_of_perm h'' (by intro; tauto)
    exact s.beside (show {x,z,y} ∈ H from mem_of_perm h (by intro; tauto)) yr.symm e
  have xw : x ≠ w := by
    rintro rfl
    exact s.no_triangle xy.rev yz zw.rev
  have h₃ : {z,y,x} ∈ H := mem_of_perm h (by intro; tauto)
  have h₄ := (s.block4 sq wt.rev zw.rev yz.rev tz yw.symm).resolve_right
    (s.beside h₃ xw.symm)
  exact ⟨t,r,x,y,z,w,tr,rx,xy,yz,zw,wt,h,h',h'',h₄⟩

end PA757.Cycles
