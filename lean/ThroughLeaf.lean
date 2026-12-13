import Push
/- Linearity and moved marks as in AtMostInsert. The new cost calculation uses Push.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

open PA757.AtMost

theorem Stripped.add_leaf_forces (h : Stripped H K F v a b f g M)
    (hd : d ∈ verts F) (dd : deg F d = 1) (ud : ¬ Available F d)
    (hp : p ∈ verts F) (hq : q ∈ verts F) (pq : p ≠ q) (dp : d ≠ p) (dq : d ≠ q)
    (mp : 0 < (remark K F 0) p) (mq : 0 < (remark K F 0) q) (lp : deg F p ≤ 2) (lq : deg F q ≤ 2)
    (up : ¬ Available F p) (uq : ¬ Available F q)
    (hx : x ∈ verts F) (xd : x ≠ d) (xp : x ≠ p) (xq : x ≠ q) (mx : 0 < (remark K F 0) x)
    (sep : ∀ e ∈ F, (p ∈ e → q ∉ e) ∧ (d ∈ e → p ∉ e ∧ q ∉ e)) :
    ¬ F7Free (insert {p,q,d} F) := by
  have ha := h.allowed
  have hc := h.conn
  have hs := h.enough
  let e : link := {p,q,d}
  have h3 : e.card = 3 := Finset.card_eq_three.mpr ⟨p,q,d,pq,dp.symm,dq.symm,rfl⟩
  have heF : e ∉ F := fun he => (sep e he).1 (by simp [e]) (by simp [e])
  have hlin : IsL3 (insert e F) := by
    apply IsL3_insert ha.inA.1 h3
    intro f hf
    obtain ⟨n1,n2⟩ := sep f hf
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := Finset.mem_inter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_inter.mp hj
    simp only [e,Finset.mem_insert,Finset.mem_singleton] at hi' hj'
    rcases hi' with rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl <;> first | rfl | tauto
  intro hn
  have ha' : InA (insert e F) := ⟨hlin,hn⟩
  have heV : e ⊆ verts F :=
    Finset.insert_subset_iff.mpr ⟨hp,Finset.insert_subset_iff.mpr
      ⟨hq,Finset.singleton_subset_iff.mpr hd⟩⟩
  have verts_eq : verts (insert e F) = verts F := by
    rw [verts_insert, Finset.union_eq_right.mpr heV]
  have hc' : Connected (insert e F) := Linked.grow hc heF
    (Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨by simp [e],hp⟩⟩)
  have hsub : Subcubic (insert e F) := by
    intro t
    rw [deg_insert_fresh heF]
    split
    next ht =>
      simp only [e,Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> omega
    next => simpa using ha.subcubic t
  have hnon : Noncubic (insert e F) := by
    refine ⟨d,verts_eq.symm ▸ hd,?_⟩
    rw [deg_insert_fresh heF]
    split <;> omega
  have had := Allowed.of_connected ha' hsub hnon hc'
  have hs' := mark_through_leaf hs hc heF (by simp [e]) dd (by simp [e]) hp dp
    (show q ∈ e by simp [e]) hx xd xp xq mx
  refine h.no_insert heF had verts_eq hs' ?_ (show d ∈ e by simp [e]) ?_ ?_ ?_
  · have w := move_weight hd hp hq pq dp dq mp mq
    rw [h.shed.w] at w
    unfold weight at w ⊢
    rw [verts_eq]
    omega
  · simp [moveMarks]
  · intro t ht
    simp only [e,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  intro y my yn
  have yd : y ≠ d := fun eq => yn (by simp [e,eq])
  rw [moveMarks,ite_eq_right yd] at my
  exact h.shed.cold y (h.shed.pos _ (by omega))

#print axioms Stripped.add_leaf_forces
end PA757.Review.Psi
