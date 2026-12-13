module

public import OppositeChoice

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Section 7. The single-edge case and adjacency of opposite cubic neighbours.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H A B C D : System α}
  {v a b c d p q r s i j x y : α}

namespace Wing

variable (h : Wing H v a b c A B p q r s)

include h in
theorem bd (w : Wing H v c d a C D i j x y) : b ≠ d := by
  intro eq
  subst d
  have vb := (triple_ne h.ha.inA.1 h.star.mem₁).2.2
  have he := eq_of_two_common h.ha.inA.1 h.star.mem₁ w.star.mem₁ vb
    (by simp) (by simp) (by simp) (by simp)
  exact h.noac _ h.star.mem₁ (by simp) (by rw [he]; simp)

include h in
theorem align (w : Wing H v c d a A B i j x y) (hA : A.card = 1) :
    ∃ t u z, Wing H v a b c A B d t u z := by
  have hd : d ∈ ({b,p,q} : Finset α) := by
    have he := w.edge
    rw [h.samePoint hA,Finset.mem_singleton] at he
    rw [← he]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with hb|hp|hq
  · exact (h.bd w hb.symm).elim
  · subst d; exact ⟨q,r,s,h⟩
  subst d
  exact ⟨p,s,r,h.flip⟩

include h in
theorem no_return (w : Wing H v c p a A B b q x y) : s ≠ x := by
  intro hsx
  subst x
  have h₁ : ({b,v,a} : Finset α) ∈ H := mem_of_perm h.star.mem₁ (by intro t; tauto)
  have h₂ := h.edgeH
  have h₃ : ({b,c,s} : Finset α) ∈ H := mem_of_perm w.star.mem₂ (by intro t; tauto)
  have hres := (isClosedIn_of_mem_comps h.aSide).1 h.edge
  have hd := (Finset.mem_filter.mp hres).2
  have h₁₂ : ({b,v,a} : Finset α) ≠ {b,p,q} := fun e =>
    Finset.disjoint_left.mp hd (show a ∈ _ by rw [← e]; simp) (by simp)
  have h₁₃ : ({b,v,a} : Finset α) ≠ {b,c,s} := fun e =>
    h.noac _ h₁ (by simp) (by rw [e];simp)
  have h₂₃ : ({b,p,q} : Finset α) ≠ {b,c,s} := fun e =>
    Finset.disjoint_left.mp hd (show c ∈ _ by rw [e];simp) (by simp)
  have db := le_antisymm (h.ha.subcubic b) (three_le_deg h₁ h₂ h₃
    (by simp) (by simp) (by simp) h₁₂ h₁₃ h₂₃)
  exact not_both_triples h.ha.inA (star3_of_edges db h₁ h₂ h₃ h₁₂ h₁₃ h₂₃)
    (mem_of_perm w.star.mem₁ (by intro t; tauto)) h.star.mem₃

include h in
theorem singleton (w : Wing H v c p a A B b j x y) (hA : A.card = 1) : False := by
  have hj : j ∈ ({b,p,q} : Finset α) := by
    have he := w.edge
    rw [h.samePoint hA,Finset.mem_singleton] at he
    rw [← he]; simp
  have jq : j = q := by
    have njb := w.pq
    have njp := w.flip.bp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    tauto
  subst j
  have haven := h.left.earlier.available_of_U h.left.allowed h.left.free
    (by have := h.left.order; omega) (by have := h.left.value; omega) h.flip.pA
  have hrx := h.flip.force_same w.flip haven.not_incomp_self
  have hu := h.small_other hA
  have hl := h.right.low h.right.allowed h.right.free h.right.size
  have hm := h.right.order
  obtain ⟨dr,he⟩ := hl.two_partners h.right.allowed.inA (by omega) hu h.rB h.sB w.rB
    (h.no_return w) h.irs hrx
  have dx := (hl.two_partners h.right.allowed.inA (by omega) hu w.rB w.sB h.rB
    (w.no_return h) w.irs hrx.symm).1
  have h2 := hl.corner hu he (by simp) (by simp)
    (triple_ne h.right.allowed.inA.1 he).2.1 dr
  omega

include h in
theorem all_same (w : Wing H v c d a A B i j x y) : False := by
  by_cases hA : A.card = 1
  · obtain ⟨q',r',s',h'⟩ := h.align w hA
    obtain ⟨j',x',y',w'⟩ := w.align h hA
    exact h'.singleton w' hA
  exact h.excludes_same w hA

end Wing

theorem Minimum.opposite [Infinite α] (h : Minimum H) (hcd : CubicDeletion H)
    (hl : Low α H.card (H.card + 1)) (ht : SmallTools α H.card (H.card + 1)) :
    Opposite H := by
  intro v a b c d dv h1 h2 he da dc
  by_contra hn
  obtain ⟨A,B,p,q,r,s,u⟩ := Wing.exists_of h hcd hl ht dv h1 h2 he da dc hn
  obtain ⟨C,D,i,j,x,y,w⟩ := Wing.exists_of h hcd hl ht dv h2 h1 he.symm dc da
    (fun e => hn e.symm)
  have l := w.aSide
  have r : D ∈ comps (del H {c,a}) := by rw [w.components]; simp
  have ne := w.ne
  rw [Finset.pair_comm c a,u.components] at l r
  simp only [Finset.mem_insert,Finset.mem_singleton] at l r
  rcases l with rfl|rfl <;> rcases r with rfl|rfl
  · exact ne rfl
  · exact u.all_same w
  · exact u.excludes_other w
  exact ne rfl

end PA757
