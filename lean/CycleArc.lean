module

public import CycleBasic

/-! Pan Arabica Systems. Consecutive labels and their shared degree-two point. -/
@[expose] public section
open E757
namespace PA757.Cycles
variable {α : Type*} [DecidableEq α] {H : System α}
  {x y z w u v a b c d p q : α} {e f g : Finset α}

structure Arc (H : System α) (x a y : α) : Prop where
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
  obtain ⟨y,c,rfl,k⟩ := s.label h.da he ha
  refine ⟨y, ⟨b,h⟩, ⟨c,k⟩, ?_⟩
  rintro rfl
  exact hne (eq_of_two_common s.L he h.edge (unequal_deg h.dx h.da)
    (by simp) (by simp) (by simp) (by simp))

theorem Frame.consecutive (s : Frame H) (h : Arc H x a y) : (adjGraph H).Adj x y := by
  obtain ⟨b,j⟩ := h.left
  obtain ⟨c,k⟩ := h.right
  have e : {a,x,b} ∈ H := mem_of_perm j.edge (by intro; tauto)
  have f : {a,y,c} ∈ H := mem_of_perm k.edge (by intro; tauto)
  refine s.opp j.da e f ?_ j.dx k.dx
  intro he
  have hm : y ∈ ({a,x,b} : Finset α) := by rw [he]; simp
  simp [unequal_deg k.dx j.da,h.ne.symm,unequal_deg k.dx j.db] at hm

theorem Frame.arc_leaf (s : Frame H) (h : Arc H x a y) :
    deg (del H {x}) a = 1 := by
  have h1 := neighbor_loss s.L h.ax
  have h2 := h.da
  omega

theorem Frame.apart (s : Frame H) (h : Arc H x a y) (k : Arc H x b z)
    (hab : a ≠ b) (o : Outer H y a c) (o' : Outer H z b d) :
    Disjoint ({y,a,c} : Finset α) {z,b,d} :=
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

end PA757.Cycles
