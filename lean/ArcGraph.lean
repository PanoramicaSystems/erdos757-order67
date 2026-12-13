import Rings
/- CycleArc and CycleGraph with the ordinary-point restriction.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys}
  {x y z w u v a b c d p q r t : ℝ} {e f g : link}

structure Arc (H : sys) (x a y : ℝ) : Prop where
  left : ∃ b, Outer H x a b
  right : ∃ c, Outer H y a c
  ne : x ≠ y

theorem Arc.rev (h : Arc H x a y) : Arc H y a x :=
  ⟨h.right,h.left,h.ne.symm⟩

theorem Arc.dx (h : Arc H x a y) : deg H x = 3 := by
  obtain ⟨_,o⟩ := h.left
  exact o.dx

theorem Arc.dy (h : Arc H x a y) : deg H y = 3 := h.rev.dx

theorem Arc.da (h : Arc H x a y) : deg H a = 2 := by
  obtain ⟨_,o⟩ := h.left
  exact o.da

theorem Arc.ax (h : Arc H x a y) : (adjGraph H).Adj x a := by
  obtain ⟨_,o⟩ := h.left
  exact o.ax

theorem Frame.next (s : Frame H) (h : Outer H x a b) :
    ∃ y, Arc H x a y := by
  obtain ⟨e,he,ha,hne⟩ := exists_other_edge h.da h.edge (by simp)
  obtain ⟨y,c,rfl,k⟩ := s.label (h.ordinary s) h.da he ha
  refine ⟨y, ⟨b,h⟩, ⟨c,k⟩, ?_⟩
  rintro rfl
  exact hne (eq_of_two_common s.L he h.edge (unequal_deg h.dx h.da)
    (by simp) (by simp) (by simp) (by simp))

theorem Frame.consecutive (s : Frame H) (h : Arc H x a y) : (adjGraph H).Adj x y := by
  obtain ⟨b,j⟩ := h.left
  obtain ⟨c,k⟩ := h.right
  have e : {a,x,b} ∈ H := mem_of_perm j.edge (by intro; tauto)
  have f : {a,y,c} ∈ H := mem_of_perm k.edge (by intro; tauto)
  refine s.root.meets (j.ordinary s) j.da e f ?_ j.dx k.dx
  intro he
  have hm : y ∈ ({a,x,b} : link) := by rw [he]; simp
  simp [unequal_deg k.dx j.da,h.ne.symm,unequal_deg k.dx j.db] at hm

theorem Frame.arc_leaf (s : Frame H) (h : Arc H x a y) :
    deg (del H {x}) a = 1 := by
  have h1 := neighbor_loss s.L h.ax
  have h2 := h.da
  omega

theorem Frame.apart (s : Frame H) (h : Arc H x a y) (k : Arc H x b z)
    (hab : a ≠ b) (o : Outer H y a c) (o' : Outer H z b d) :
    Disjoint ({y,a,c} : link) {z,b,d} :=
  s.sep h.dx (mem_del_of_not_mem o.edge (o.not_mem h.dx h.ne.symm))
    (mem_del_of_not_mem o'.edge (o'.not_mem k.dx k.ne.symm))
    (by simp) (by simp) hab (s.arc_leaf h) (s.arc_leaf k)

theorem Frame.distinct (s : Frame H) (h : Arc H x a y) (k : Arc H x b z)
    (hab : a ≠ b) : y ≠ z := by
  obtain ⟨c,o⟩ := h.right
  obtain ⟨d,o'⟩ := k.right
  have hh := s.apart h k hab o o'
  rintro rfl
  exact Finset.disjoint_left.mp hh (show y ∈ _ by simp) (by simp)

theorem Frame.unique_right (_s : Frame H) (h : Arc H x a y) (k : Arc H x a z) :
    y = z := by
  obtain ⟨b,o⟩ := h.left
  obtain ⟨c,p⟩ := h.right
  obtain ⟨d,q⟩ := k.right
  have ne := o.not_core p.dx h.ne (e := {y,a,c}) (by simp)
  have ne' := o.not_core q.dx k.ne (e := {z,a,d}) (by simp)
  rcases eq_of_two_of_deg o.da.le o.edge p.edge (by simp) (by simp)
    ne q.edge (by simp) with he|he
  · exact (ne' he.symm).elim
  by_contra hne
  exact p.not_mem q.dx hne (by rw [← he]; simp)



theorem Frame.unique_outer (s : Frame H) (o : Outer H x a b) (o' : Outer H x c d) :
    ({x,a,b} : link) = {x,c,d} := by
  by_contra hn
  have hab := (triple_ne s.L o.edge).2.2
  have hxc := unequal_deg o.dx o'.da
  have hac : a ≠ c := by
    rintro rfl
    exact hn (eq_of_two_common s.L o.edge o'.edge hxc (by simp) (by simp) (by simp) (by simp))
  have hbc : b ≠ c := by
    rintro rfl
    exact hn (eq_of_two_common s.L o.edge o'.edge hxc (by simp) (by simp) (by simp) (by simp))
  obtain ⟨y,hy⟩ := s.next o
  obtain ⟨z,hz⟩ := s.next o.flip
  obtain ⟨w,hw⟩ := s.next o'
  have hyz := s.distinct hy hz hab
  have hyw := s.distinct hy hw hac
  have hzw := s.distinct hz hw hbc
  obtain ⟨_,e,he,hxe,hye⟩ := adj_iff_incident.mp (s.consecutive hy)
  have key : ∀ {u v : ℝ}, Arc H x u v → v ∈ e := by
    intro u v h
    obtain ⟨_,f,hf,hxf,hvf⟩ := adj_iff_incident.mp (s.consecutive h)
    rcases eq_of_three_of_deg (s.sd x) o.edge o'.edge he (by simp) (by simp) hxe
      hn (o.not_core hy.dy hy.ne hye) (o'.not_core hy.dy hy.ne hye) hf hxf with h'|h'|h'
    · exact (o.not_core h.dy h.ne hvf h'.symm).elim
    · exact (o'.not_core h.dy h.ne hvf h'.symm).elim
    · exact h' ▸ hvf
  have he' := tri_eq_of_subset (s.L.card3 _ he) hxe hye (key hz) hy.ne hz.ne hyz
  have hm := key hw
  rw [← he'] at hm
  simp [hw.ne.symm,hyw.symm,hzw.symm] at hm

theorem Frame.point_on (s : Frame H) (o : Outer H x a b) (h : Arc H x c y) :
    c ∈ ({x,a,b} : link) := by
  obtain ⟨d,o'⟩ := h.left
  rw [s.unique_outer o o']
  simp

def Next (H : sys) (x y : ℝ) : Prop := ∃ a, Arc H x a y

theorem Next.rev (h : Next H x y) : Next H y x := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.rev⟩

theorem Next.ne (h : Next H x y) : x ≠ y := by
  obtain ⟨a,ha⟩ := h
  exact ha.ne

theorem Next.dx (h : Next H x y) : deg H x = 3 := by
  obtain ⟨a,ha⟩ := h
  exact ha.dx

theorem Next.dy (h : Next H x y) : deg H y = 3 := h.rev.dx

theorem Next.outer (h : Next H x y) : ∃ a b, Outer H x a b := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.left⟩

theorem Next.adj (h : Next H x y) (s : Frame H) : (adjGraph H).Adj x y := by
  obtain ⟨a,ha⟩ := h
  exact s.consecutive ha

theorem Frame.no_triangle (s : Frame H) (xy : Next H x y) (xz : Next H x z) :
    ¬ Next H y z := by
  rintro ⟨c,h⟩
  obtain ⟨a,ha⟩ := xy
  obtain ⟨b,hb⟩ := xz
  have hab : a ≠ b := by
    rintro rfl
    exact h.ne (s.unique_right ha hb)
  obtain ⟨d,o⟩ := ha.right
  obtain ⟨p,o'⟩ := hb.right
  exact Finset.disjoint_left.mp (s.apart ha hb hab o o') (s.point_on o h) (s.point_on o' h.rev)

theorem Frame.advance (s : Frame H) (xy : Next H x y) : ∃ z, Next H y z ∧ x ≠ z := by
  obtain ⟨a,h⟩ := xy
  obtain ⟨b,o⟩ := h.right
  obtain ⟨z,k⟩ := s.next o.flip
  exact ⟨z, ⟨b,k⟩, s.distinct h.rev k (triple_ne s.L o.edge).2.2⟩

theorem Frame.outer_of_arcs (s : Frame H) (ha : Arc H x a y) (hb : Arc H x b z)
    (hne : y ≠ z) : Outer H x a b := by
  obtain ⟨c,o⟩ := ha.left
  have hab : a ≠ b := by
    rintro rfl
    exact hne (s.unique_right ha hb)
  have he := tri_eq_of_subset (s.L.card3 _ o.edge) (show x ∈ _ by simp) (show a ∈ _ by simp)
    (s.point_on o hb) (unequal_deg ha.dx ha.da) (unequal_deg hb.dx hb.da) hab
  exact ⟨he.symm ▸ o.edge, ha.dx, ha.da, hb.da⟩

theorem Frame.only_next (s : Frame H) (xy : Next H x y) (xz : Next H x z)
    (hne : y ≠ z) (xw : Next H x w) : w = y ∨ w = z := by
  obtain ⟨a,ha⟩ := xy
  obtain ⟨b,hb⟩ := xz
  obtain ⟨c,hc⟩ := xw
  have hm := s.point_on (s.outer_of_arcs ha hb hne) hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact ((unequal_deg hc.dx hc.da) rfl).elim
  · exact Or.inl (s.unique_right hc ha)
  · exact Or.inr (s.unique_right hc hb)

theorem Frame.start (s : Frame H) : ∃ x y, Next H x y := by
  obtain ⟨a,da,ord⟩ := s.ordinary
  obtain ⟨e,he,hae⟩ := in_verts_iff.mp (mem_verts_of_deg_pos (show 0 < deg H a by omega))
  obtain ⟨x,b,_,o⟩ := s.label ord da he hae
  obtain ⟨y,h⟩ := s.next o
  exact ⟨x,y,a,h⟩

/-- Every two labels two steps apart are adjacent in the shadow. -/
def Square (H : sys) : Prop :=
  ∀ {x y z : ℝ}, Next H x y → Next H y z → x ≠ z → (adjGraph H).Adj x z


#print axioms Frame.start
end PA757.Review.Psi.Rings

