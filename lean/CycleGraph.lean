module

public import CycleArc

/-! Pan Arabica Systems. Every label occurs on one outer edge. -/
@[expose] public section
open E757
namespace PA757.Cycles
variable {α : Type*} [DecidableEq α] {H : System α}
  {x y z w u v a b c d p q r t : α} {e f g : Finset α}

theorem Frame.unique_outer (s : Frame H) (o : Outer H x a b) (o' : Outer H x c d) :
    ({x,a,b} : Finset α) = {x,c,d} := by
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
  have key : ∀ {u v : α}, Arc H x u v → v ∈ e := by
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
    c ∈ ({x,a,b} : Finset α) := by
  obtain ⟨d,o'⟩ := h.left
  rw [s.unique_outer o o']
  simp

def Next (H : System α) (x y : α) : Prop := ∃ a, Arc H x a y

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
  obtain ⟨a,ha,da⟩ := s.root.allowed.noncubic H (Finset.Subset.refl _) s.root.free.1
  have ha' := s.minD ha
  obtain ⟨e,he,hae⟩ := in_verts_iff.mp ha
  obtain ⟨x,b,_,o⟩ := s.label (show deg H a = 2 by omega) he hae
  obtain ⟨y,h⟩ := s.next o
  exact ⟨x,y,a,h⟩

/-- Every two labels two steps apart are adjacent in the shadow. -/
def Square (H : System α) : Prop :=
  ∀ {x y z : α}, Next H x y → Next H y z → x ≠ z → (adjGraph H).Adj x z

end PA757.Cycles
