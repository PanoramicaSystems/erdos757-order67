module

public import CycleGraph

/-! Pan Arabica Systems. A local proof that the square conditions force a block of six labels. -/
@[expose] public section
open E757
namespace PA757.Cycles
variable {α : Type*} [DecidableEq α] {H : System α}
  {x y z w u v a b c d p q r t : α} {e f g : Finset α}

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
  have hm : y ∈ ({z,x,w} : Finset α) := by rw [← hh]; simp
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
    ({r,x,y} : Finset α) ∉ H := by
  intro hf
  have h := (triple_ne s.L he).1
  have hh := eq_of_two_common s.L he hf h (by simp) (by simp) (by simp) (by simp)
  have hm : z ∈ ({r,x,y} : Finset α) := by rw [← hh]; simp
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

end PA757.Cycles
