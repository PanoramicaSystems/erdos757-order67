module

public import OppositeWing

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Section 7. Choices of crossing terminals when the two three-terminal lists
lie on distinct sides, or when both lie on a common nonsingleton side.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H A B C D : System α}
  {v a b c d p q r s i j x y t u : α} {T W e : Finset α}

theorem together (h : ¬ Incomp H p q) : ∃ T, IsTauSet H T ∧ p ∈ T ∧ q ∈ T := by
  unfold Incomp at h
  push Not at h
  exact h

theorem LowSide.squares {M L : ℕ} (h : LowSide H M L)
    (hp : p ∈ verts H) (hq : q ∈ verts H) (hr : r ∈ verts H) (hs : s ∈ verts H)
    (dp : deg H p ≤ 2) (dq : deg H q ≤ 2) (dr : deg H r ≤ 2) (ds : deg H s ≤ 2)
    (pq : p ≠ q) (rs : r ≠ s)
    (ipr : Incomp H p r) (ips : Incomp H p s) (iqr : Incomp H q r) (iqs : Incomp H q s) :
    False :=
  h.tools.noSquare h.allowed h.free (by have := h.order; omega) h.size h.value
    pq rs hp hq hr hs dp dq dr ds ipr ips iqr iqs

namespace Wing

variable (h : Wing H v a b c A B p q r s)

include h in
theorem flip : Wing H v a b c A B q p s r := by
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
theorem edgeH : ({b,p,q} : Finset α) ∈ H :=
  del_subset _ _ ((isClosedIn_of_mem_comps h.aSide).1 h.edge)

include h in
theorem samePoint (hA : A.card = 1) : A = {{b,p,q}} := by
  symm
  exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h.edge)
    (by rw [Finset.card_singleton,hA])

include h in
theorem small_other (hA : A.card = 1) : U B ≤ 1 := by
  have h1 : U A = 2 := by
    rw [h.samePoint hA]
    exact U_singleton (h.left.allowed.inA.1.card3 _ h.edge)
  have := h.sum
  omega

include h in
theorem exclusive (hA : A.card ≠ 1) (he : e ∈ H) (hc : c ∈ e) : p ∉ e := by
  intro hp
  have dp := h.left.corner hA h.edge (by simp) (by simp) h.bp h.leaf h.dp
  have ha := h.ha.inA.mono (del_subset H {c})
  have hp' : ({a,p,r} : Finset α) ∈ del H {c} := Finset.mem_filter.mpr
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
theorem forbidden (w : Wing H v c d a C D i j x y)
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
theorem force_same (w : Wing H v c d a A B i j x y)
    (hp : ¬ Incomp A p i) : Incomp B s y := by
  by_contra hs
  obtain ⟨T,ht,hp,hi⟩ := together hp
  obtain ⟨W,hw,hs,hy⟩ := together hs
  exact h.forbidden w ht hw hp hs (Finset.mem_union_left _ hi) (Finset.mem_union_right _ hy)

include h in
theorem same_large (w : Wing H v c d a A B i j x y)
    (hA : A.card ≠ 1) : Incomp B s y := by
  apply h.force_same w
  apply h.left.outside hA h.edge (by simp) (by simp) h.bp h.leaf h.dp w.pA w.dp
  have hi := w.exclusive hA h.star.mem₂ (by simp)
  have hj := w.exclusive hA h.star.mem₃ (by simp)
  have hd := w.exclusive hA h.star.mem₁ (by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi hj hd ⊢
  exact ⟨hd.2.2,hi.2.1,hj.2.1⟩

include h in
theorem excludes_same (w : Wing H v c d a A B i j x y)
    (hA : A.card ≠ 1) : False :=
  h.right.squares h.rB h.sB w.rB w.sB h.dr h.ds w.dr w.ds h.rs w.rs
    (h.flip.same_large w.flip hA) (h.flip.same_large w hA)
    (h.same_large w.flip hA) (h.same_large w hA)

include h in
theorem skips (w : Wing H v c d a B A i j x y)
    (hA : A.card ≠ 1) : x ∉ ({b,p,q} : Finset α) := by
  have hx := h.exclusive hA w.star.mem₂ (by simp)
  have hy := h.flip.exclusive hA w.star.mem₂ (by simp)
  have h' := h.exclusive hA w.star.mem₃ (by simp)
  have h'' := h.flip.exclusive hA w.star.mem₃ (by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx hy h' h'' ⊢
  refine ⟨?_,Ne.symm hx.2.2,Ne.symm hy.2.2⟩
  intro xb
  obtain ⟨_,f,hf,hxf,hyf⟩ :=
    adj_iff_incident.mp (w.right.adj w.rB w.sB w.dr w.ds w.irs)
  have heq := leaf_only h.leaf h.edge (by simp) hf (xb ▸ hxf)
  rw [heq] at hyf
  simp only [Finset.mem_insert,Finset.mem_singleton] at hyf
  rcases hyf with yb|yp|yq
  · exact w.rs (xb.trans yb.symm)
  · exact h'.2.2 yp.symm
  exact h''.2.2 yq.symm

include h in
theorem force_other (w : Wing H v c d a B A i j x y)
    (hA : A.card ≠ 1) : Incomp B s i := by
  have hp := h.left.outside hA h.edge (by simp) (by simp) h.bp h.leaf h.dp
    w.sB w.ds (h.skips w.flip hA)
  by_contra hs
  obtain ⟨T,ht,hp,hy⟩ := together hp
  obtain ⟨W,hw,hs,hi⟩ := together hs
  exact h.forbidden w ht hw hp hs (Finset.mem_union_right _ hi) (Finset.mem_union_left _ hy)

include h in
theorem other_large (w : Wing H v c d a B A i j x y) (hA : A.card ≠ 1) : False :=
  h.right.squares h.rB h.sB w.pA w.flip.pA h.dr h.ds w.dp w.dq h.rs w.pq
    (h.flip.force_other w hA) (h.flip.force_other w.flip hA)
    (h.force_other w hA) (h.force_other w.flip hA)

include h in
theorem excludes_other (w : Wing H v c d a B A i j x y) : False := by
  by_cases hA : A.card = 1
  · apply w.other_large h
    intro hB
    have h1 := h.small_other hA
    have h2 : U B = 2 := by
      rw [w.samePoint hB]
      exact U_singleton (w.left.allowed.inA.1.card3 _ w.edge)
    omega
  exact h.other_large w hA

end Wing
end PA757
