import ArcGraph
/- Closure in the square case, adapted from CycleSquare and CycleSix.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys}
  {x y z w u v a b c d p q r t : ℝ} {e f g : link}

/-- If two cubic neighbours are not on a specified core edge, they are on
the other core edge. -/
theorem Frame.other_core (s : Frame H) (next : Next H x y)
    (he : e ∈ H) (hxe : x ∈ e) (hye : y ∈ e)
    (dz : deg H z = 3) (dw : deg H w = 3)
    (xz : (adjGraph H).Adj x z) (xw : (adjGraph H).Adj x w)
    (zw : z ≠ w) (ze : z ∉ e) (we : w ∉ e) : {x,z,w} ∈ H := by
  obtain ⟨a,b,o⟩ := next.outer
  obtain ⟨hxz,f,hf,hxf,hzf⟩ := adj_iff_incident.mp xz
  obtain ⟨hxw,g,hg,hxg,hwg⟩ := adj_iff_incident.mp xw
  have ef : e ≠ f := by rintro rfl; contradiction
  rcases eq_of_three_of_deg (s.sd x) o.edge he hf (by simp) hxe hxf
    (o.not_core next.dy next.ne hye) (o.not_core dz hxz hzf) ef hg hxg with h|h|h
  · exact (o.not_core dw hxw hwg h.symm).elim
  · exact (we (h ▸ hwg)).elim
  · subst g
    rwa [tri_eq_of_subset (s.L.card3 _ hf) hxf hzf hwg hxz hxw zw]

theorem Frame.block4 (s : Frame H) (sq : Square H)
    (xy : Next H x y) (yz : Next H y z) (zw : Next H z w)
    (xz : x ≠ z) (yw : y ≠ w) :
    {x,y,z} ∈ H ∨ {y,z,w} ∈ H := by
  have xw : x ≠ w := by
    rintro rfl
    exact s.no_triangle xy.rev yz zw.rev
  obtain ⟨_,e,he,hy,hz⟩ := adj_iff_incident.mp (yz.adj s)
  by_contra! hn
  have hx : x ∉ e := fun hx => hn.1
    ((tri_eq_of_subset (s.L.card3 _ he) hx hy hz xy.ne xz yz.ne).symm ▸ he)
  have hw : w ∉ e := fun hw => hn.2
    ((tri_eq_of_subset (s.L.card3 _ he) hy hz hw yz.ne yw zw.ne).symm ▸ he)
  have h1 := s.other_core yz he hy hz xy.dx zw.dy (xy.rev.adj s)
    (sq yz zw yw) xw hx hw
  have h2 := s.other_core yz.rev he hz hy xy.dx zw.dy (sq xy yz xz).symm
    (zw.adj s) xw hx hw
  have hh := eq_of_two_common s.L h1 h2 xw (by simp) (by simp) (by simp) (by simp)
  have hm : y ∈ ({z,x,w} : link) := by rw [← hh]; simp
  simp [yz.ne,xy.ne.symm,yw] at hm

theorem Frame.center (s : Frame H) (sq : Square H) :
    ∃ x y z, Next H x y ∧ Next H y z ∧ {x,y,z} ∈ H := by
  obtain ⟨x,y,xy⟩ := s.start
  obtain ⟨z,yz,xz⟩ := s.advance xy
  obtain ⟨w,zw,yw⟩ := s.advance yz
  rcases s.block4 sq xy yz zw xz yw with h|h
  · exact ⟨x,y,z,xy,yz,h⟩
  · exact ⟨y,z,w,yz,zw,h⟩

theorem Frame.beside (s : Frame H) (he : {x,y,z} ∈ H) (hr : r ≠ z) :
    ({r,x,y} : link) ∉ H := by
  intro hf
  have h := (triple_ne s.L he).1
  have hh := eq_of_two_common s.L he hf h (by simp) (by simp) (by simp) (by simp)
  have hm : z ∈ ({r,x,y} : link) := by rw [← hh]; simp
  obtain ⟨-,hxz,hyz⟩ := triple_ne s.L he
  simp [hr.symm,hxz.symm,hyz.symm] at hm

theorem Frame.extend_center (s : Frame H) (sq : Square H) (he : {x,y,z} ∈ H)
    (rx : Next H r x) (xy : Next H x y) (yz : Next H y z)
    (zw : Next H z w) (ry : r ≠ y) (yw : y ≠ w) :
    {y,r,w} ∈ H := by
  have rz : r ≠ z := by
    rintro rfl
    exact s.no_triangle rx.rev xy yz.rev
  have xw : x ≠ w := by
    rintro rfl
    exact s.no_triangle xy.rev yz zw.rev
  have rw : r ≠ w := by
    rintro rfl
    rcases s.block4 sq zw rx xy (triple_ne s.L he).2.1.symm ry with h|h
    · exact s.beside (show {x,z,y} ∈ H from mem_of_perm he (by intro; tauto)) ry
        (mem_of_perm h (by intro; tauto))
    · exact s.beside he rz h
  exact s.other_core xy.rev he (by simp) (by simp) rx.dx zw.dy
    (sq rx xy ry).symm (sq yz zw yw) rw
    (by simp [rx.ne,ry,rz]) (by simp [xw.symm,yw.symm,zw.ne.symm])



/-- If r,x,y,z,w is a segment and xyz is an edge, taking one more
label t at r completes a six-cycle. -/
structure Hex (H : sys) (t r x y z w : ℝ) : Prop where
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
  have key : ({y,r,w} : link) ≠ {t,r,x} := by
    intro hq
    have hm : y ∈ ({t,r,x} : link) := by rw [← hq]; simp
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


#print axioms Frame.hex
end PA757.Review.Psi.Rings

