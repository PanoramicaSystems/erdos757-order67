import SideWing
/- Adaptation of OppositeChoice.lean using Firm and its leaf and corner tests.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}
namespace Paired

variable (h : Paired H v a b c A B p q r s)

include h in
theorem flip : Paired H v a b c A B q p s r := by
  refine ⟨h.ha,h.da,h.noac,star3_of_edges h.da h.star.mem₁ h.star.mem₃ h.star.mem₂
    h.star.ne₁₃ h.star.ne₁₂ h.star.ne₂₃.symm,h.ne,h.components,h.drop,h.left,h.right,
    h.sum,?_,h.leaf,h.dq,h.dp,h.ds,h.dr,h.sB,h.rB,h.irs.symm⟩
  rw [Finset.pair_comm q p]
  exact h.edge

include h in
theorem aSide : A ∈ comps (del H {a,c}) := by rw [h.components]; simp

include h in
theorem pA : p ∈ verts A := mem_verts_of_mem h.edge (by simp)

include h in
theorem bp : b ≠ p := (triple_ne h.left.allowed.inA.1 h.edge).1

include h in
theorem pq : p ≠ q := (triple_ne h.left.allowed.inA.1 h.edge).2.2

include h in
theorem rs : r ≠ s := (h.star.distinct h.ha.inA.1).2.2.2.2.1.2

include h in
theorem edgeH : ({b,p,q} : link) ∈ H :=
  del_subset _ _ ((isClosedIn_of_mem_comps h.aSide).1 h.edge)

include h in
theorem samePoint (hA : A.card = 1) : A = {{b,p,q}} := by
  symm
  exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h.edge)
    (by rw [Finset.card_singleton,hA])

include h in
theorem exclusive (hA : A.card ≠ 1) (he : e ∈ H) (hc : c ∈ e) : p ∉ e := by
  intro hp
  have dp := h.left.corner hA h.edge (by simp) (by simp) h.bp h.leaf h.dp
  have ha := h.ha.inA.mono (del_subset H {c})
  have hp' : ({a,p,r} : link) ∈ del H {c} := Finset.mem_filter.mpr
    ⟨h.star.mem₂,Finset.disjoint_singleton_right.mpr (h.noac _ h.star.mem₂ (by simp))⟩
  have d1 := Cross.incident_deg ha hp' (by simp) (by simp) (triple_ne ha.1 hp').1
  rw [del_del_eq,← component_deg h.aSide h.pA] at d1
  have cp : c ≠ p := fun eq => h.noac _ h.star.mem₂ (by simp) (by simp [eq])
  have d2 := Cross.incident_deg h.ha.inA he hc hp cp
  have d3 := h.ha.subcubic p
  omega

theorem star_hit (u : Star3 H a v b p r q s) (hv : v ∈ T)
    (hp : p ∈ T ∨ r ∈ T) (hq : q ∈ T ∨ s ∈ T) (he : e ∈ H) (ha : a ∈ e) :
    (e ∩ T).Nonempty := by
  rcases u.eq_of_mem _ he ha with rfl|rfl|rfl
  · exact ⟨v,Finset.mem_inter.mpr ⟨by simp,hv⟩⟩
  · rcases hp with hp|hr
    · exact ⟨p,Finset.mem_inter.mpr ⟨by simp,hp⟩⟩
    exact ⟨r,Finset.mem_inter.mpr ⟨by simp,hr⟩⟩
  rcases hq with hq|hs
  · exact ⟨q,Finset.mem_inter.mpr ⟨by simp,hq⟩⟩
  exact ⟨s,Finset.mem_inter.mpr ⟨by simp,hs⟩⟩

include h in
theorem forbidden (w : Paired H v c d a C D i j x y)
    (ht : IsTauSet A T) (hw : IsTauSet B W)
    (hp : p ∈ T) (hs : s ∈ W) (hi : i ∈ T ∪ W) (hy : y ∈ T ∪ W) : False := by
  have hu := Cross.comp_glue (h.ha.inA.mono (del_subset _ _)) h.components h.ne ht hw
  have cov : IsTransversal H (insert v (T ∪ W)) := by
    intro e he
    by_cases ha : a ∈ e
    · exact star_hit h.star (by simp) (Or.inl (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ hp))) (Or.inr (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ hs))) he ha
    by_cases hc : c ∈ e
    · exact star_hit w.star (by simp) (Or.inl (Finset.mem_insert_of_mem hi))
        (Or.inr (Finset.mem_insert_of_mem hy)) he hc
    exact isTransversal_mono (Finset.subset_insert _ _) hu.1 _
      (Finset.mem_filter.mpr ⟨he,by simp [ha,hc]⟩)
  have hc := (tau_le_card cov).trans (Finset.card_insert_le _ _)
  rw [hu.2,h.drop] at hc
  omega

include h in
theorem force_same (w : Paired H v c d a A B i j x y)
    (hp : ¬ Incomp A p i) : Incomp B s y := by
  by_contra hs
  obtain ⟨T,ht,hp,hi⟩ := together hp
  obtain ⟨W,hw,hs,hy⟩ := together hs
  exact h.forbidden w ht hw hp hs (Finset.mem_union_left _ hi) (Finset.mem_union_right _ hy)

include h in
theorem same_large (w : Paired H v c d a A B i j x y)
    (hA : A.card ≠ 1) : Incomp B s y := by
  apply h.force_same w
  apply h.left.outside hA h.edge (by simp) (by simp) h.bp h.leaf h.dp w.pA w.dp
  have hi := w.exclusive hA h.star.mem₂ (by simp)
  have hj := w.exclusive hA h.star.mem₃ (by simp)
  have hd := w.exclusive hA h.star.mem₁ (by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi hj hd ⊢
  exact ⟨hd.2.2,hi.2.1,hj.2.1⟩

include h in
theorem excludes_same (w : Paired H v c d a A B i j x y)
    (hA : A.card ≠ 1) : False :=
  h.right.squares h.rB h.sB w.rB w.sB h.dr h.ds w.dr w.ds h.rs w.rs
    (h.flip.same_large w.flip hA) (h.flip.same_large w hA)
    (h.same_large w.flip hA) (h.same_large w hA)

include h in
theorem skips (w : Paired H v c d a B A i j x y)
    (hA : A.card ≠ 1) : x ∉ ({b,p,q} : link) := by
  have hx := h.exclusive hA w.star.mem₂ (by simp)
  have hy := h.flip.exclusive hA w.star.mem₂ (by simp)
  have h' := h.exclusive hA w.star.mem₃ (by simp)
  have h'' := h.flip.exclusive hA w.star.mem₃ (by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx hy h' h'' ⊢
  refine ⟨?_,Ne.symm hx.2.2,Ne.symm hy.2.2⟩
  intro xb
  apply h.left.avoids hA h.edge (by simp) (by simp) h.bp h.leaf h.dp w.sB w.ds
    (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨fun h => w.rs (xb.trans h.symm),Ne.symm h'.2.2,Ne.symm h''.2.2⟩)
  rw [← xb]
  exact w.irs

include h in
theorem force_other (w : Paired H v c d a B A i j x y)
    (hA : A.card ≠ 1) : Incomp B s i := by
  have hp := h.left.outside hA h.edge (by simp) (by simp) h.bp h.leaf h.dp
    w.sB w.ds (h.skips w.flip hA)
  by_contra hs
  obtain ⟨T,ht,hp,hy⟩ := together hp
  obtain ⟨W,hw,hs,hi⟩ := together hs
  exact h.forbidden w ht hw hp hs (Finset.mem_union_right _ hi) (Finset.mem_union_left _ hy)

include h in
theorem other_large (w : Paired H v c d a B A i j x y) (hA : A.card ≠ 1) : False :=
  h.right.squares h.rB h.sB w.pA w.flip.pA h.dr h.ds w.dp w.dq h.rs w.pq
    (h.flip.force_other w hA) (h.flip.force_other w.flip hA)
    (h.force_other w hA) (h.force_other w.flip hA)

include h in
theorem excludes_other (w : Paired H v c d a B A i j x y) : False := by
  by_cases hA : A.card = 1
  · exact w.other_large h (h.sum.resolve_left (fun n => n hA))
  exact h.other_large w hA
end Paired
#print axioms Paired.excludes_other
end PA757.Review.Psi
