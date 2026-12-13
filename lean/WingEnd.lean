import WingChoices
/- Adaptation of Opposite.lean to the singleton and medium cases.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}
namespace Paired

variable (h : Paired H v a b c A B p q r s)

include h in
theorem bd (w : Paired H v c d a C D i j x y) : b ≠ d := by
  intro eq
  subst d
  have vb := (triple_ne h.ha.inA.1 h.star.mem₁).2.2
  have he := eq_of_two_common h.ha.inA.1 h.star.mem₁ w.star.mem₁ vb
    (by simp) (by simp) (by simp) (by simp)
  exact h.noac _ h.star.mem₁ (by simp) (by rw [he]; simp)

include h in
theorem align (w : Paired H v c d a A B i j x y) (hA : A.card = 1) :
    ∃ t u z, Paired H v a b c A B d t u z := by
  have hd : d ∈ ({b,p,q} : link) := by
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
theorem no_return (w : Paired H v c p a A B b q x y) : s ≠ x := by
  intro hsx
  subst x
  have h₁ : ({b,v,a} : link) ∈ H := mem_of_perm h.star.mem₁ (by intro t; tauto)
  have h₂ := h.edgeH
  have h₃ : ({b,c,s} : link) ∈ H := mem_of_perm w.star.mem₂ (by intro t; tauto)
  have hres := (isClosedIn_of_mem_comps h.aSide).1 h.edge
  have hd := (Finset.mem_filter.mp hres).2
  have h₁₂ : ({b,v,a} : link) ≠ {b,p,q} := fun e =>
    Finset.disjoint_left.mp hd (show a ∈ _ by rw [← e]; simp) (by simp)
  have h₁₃ : ({b,v,a} : link) ≠ {b,c,s} := fun e =>
    h.noac _ h₁ (by simp) (by rw [e];simp)
  have h₂₃ : ({b,p,q} : link) ≠ {b,c,s} := fun e =>
    Finset.disjoint_left.mp hd (show c ∈ _ by rw [e];simp) (by simp)
  have db := le_antisymm (h.ha.subcubic b) (three_le_deg h₁ h₂ h₃
    (by simp) (by simp) (by simp) h₁₂ h₁₃ h₂₃)
  exact not_both_triples h.ha.inA (star3_of_edges db h₁ h₂ h₃ h₁₂ h₁₃ h₂₃)
    (mem_of_perm w.star.mem₁ (by intro t; tauto)) h.star.mem₃

include h in
theorem singleton (w : Paired H v c p a A B b j x y) (hA : A.card = 1) : False := by
  have hj : j ∈ ({b,p,q} : link) := by
    have he := w.edge
    rw [h.samePoint hA,Finset.mem_singleton] at he
    rw [← he]; simp
  have jq : j = q := by
    have njb := w.pq
    have njp := w.flip.bp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    tauto
  subst j
  have haven := h.left.avail _ h.flip.pA
  have hrx := h.flip.force_same w.flip haven.not_incomp_self
  obtain ⟨dr,he⟩ := h.right.partners h.rB h.sB w.rB h.dr h.ds w.dr (h.no_return w) h.irs hrx
  have dx := (h.right.partners w.rB w.sB h.rB w.dr w.ds h.dr (w.no_return h) w.irs hrx.symm).1
  have h2 := h.right.corner (h.sum.resolve_left (fun n => n hA)) he (by simp) (by simp)
    (triple_ne h.right.allowed.inA.1 he).2.1 dr w.dr
  omega

include h in
theorem all_same (w : Paired H v c d a A B i j x y) : False := by
  by_cases hA : A.card = 1
  · obtain ⟨q',r',s',h'⟩ := h.align w hA
    obtain ⟨j',x',y',w'⟩ := w.align h hA
    exact h'.singleton w' hA
  exact h.excludes_same w hA


end Paired
#print axioms Paired.all_same
end PA757.Review.Psi
