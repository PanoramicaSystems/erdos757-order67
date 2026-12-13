module

public import OppositeCorner

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Section 7. The two sides of the crossing at a cubic neighbour.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F A B : System α} {v a b c d p q r s : α}

theorem del_del_eq (H : System α) (x y : α) :
    del (del H {y}) {x} = del H {x,y} := by
  ext e
  simp only [del,Finset.mem_filter,Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
  tauto

theorem no_loss (h : ∀ e ∈ H, a ∈ e → c ∉ e) : deg (del H {c}) a = deg H a := by
  unfold deg
  congr 1
  ext e
  simp only [del,Finset.mem_filter,Finset.disjoint_singleton_right]
  exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,h _ z.1 z.2⟩,z.2⟩⟩

/-- Deleting nonadjacent cubic neighbours a,c of v yields A and B.
Here A contains the third vertex b on vab, and apr,aqs cross. -/
structure Wing (H : System α) (v a b c : α) (A B : System α) (p q r s : α) : Prop where
  ha : Allowed H
  da : deg H a = 3
  noac : ∀ e ∈ H, a ∈ e → c ∉ e
  star : Star3 H a v b p r q s
  ne : A ≠ B
  components : comps (del H {a,c}) = {A,B}
  drop : tau H = tau (del H {a,c}) + 2
  left : LowSide A H.card (H.card + 1)
  right : LowSide B H.card (H.card + 1)
  sum : U A + U B ≤ 3
  edge : ({b,p,q} : Finset α) ∈ A
  leaf : deg A b = 1
  dp : deg A p ≤ 2
  dq : deg A q ≤ 2
  dr : deg B r ≤ 2
  ds : deg B s ≤ 2
  rB : r ∈ verts B
  sB : s ∈ verts B
  irs : Incomp B r s

namespace Wing

theorem from_cross [Infinite α] (h : Minimum H) (hc : CubicDrop H c)
    (hl : Low α H.card (H.card + 1)) (ht : SmallTools α H.card (H.card + 1))
    (da : deg H a = 3) (noac : ∀ e ∈ H, a ∈ e → c ∉ e)
    (dv : deg (del H {c}) v = 1)
    (w : CrossCase (del H {c}) v a b A B p q r s) : Wing H v a b c A B p q r s := by
  have ha := h.allowed.mono (del_subset H {c})
  have dac : deg (del H {c}) a = 3 := (no_loss noac).trans da
  have star := star3_of_edges da (del_subset H {c} w.star.mem₁)
    (del_subset H {c} w.star.mem₂) (del_subset H {c} w.star.mem₃)
    w.star.ne₁₂ w.star.ne₁₃ w.star.ne₂₃
  obtain ⟨⟨hav,_⟩,_,⟨bp,_,bq,_⟩,⟨_,pq,_⟩,_⟩ := star.distinct h.allowed.inA.1
  have va := mem_verts_of_mem w.star.mem₁ (show a ∈ _ by simp)
  have hf := del_strict va
  have hb := hc.free.remark hf
  have hF := ha.mono hf.1
  have cardK := hc.card_eq
  have cardF := card_eq_card_del_add_deg (del H {c}) a
  have cardA := Finset.card_le_card (isClosedIn_of_mem_comps w.left).1
  have cardB := Finset.card_le_card (isClosedIn_of_mem_comps w.right).1
  have hk : ncomp (del (del H {c}) {a}) = 2 := by
    rw [ncomp_eq_card_comps,w.components,Finset.card_pair w.ne]
  have hpos := Finset.card_pos.mpr (show (isolates (del H {c}) {a}).Nonempty from
    ⟨v,leaf_isolated dv w.star.mem₁ (by simp) (by simp) hav.symm⟩)
  obtain ⟨_,h1,_⟩ := h.earlier.one_del ha hc.free (by omega) va
  have hpot := hc.potential
  have huF : Excess (del (del H {c}) {a}) (remark (del H {c}) (del (del H {c}) {a}) 0) ≤ 4 :=
    by omega
  have mb := (w.marksA b w.yA).mpr (Or.inl rfl)
  have mp := (w.marksA p w.pA).mpr (Or.inr (Or.inl rfl))
  have mq := (w.marksA q w.qA).mpr (Or.inr (Or.inr rfl))
  have mr := (w.marksB r w.rB).mpr (Or.inl rfl)
  have ms := (w.marksB s w.sB).mpr (Or.inr rfl)
  have hcA := TerminalInheritance.cross_free ht.inheritTerm h.earlier ha hf.1 hb
    (by omega) (by omega) (by omega) w.left w.yA mb (by
      intro t ht mt
      rcases (w.marksA t ht).mp mt with h'|rfl|rfl
      · exact Or.inl h'
      · exact Or.inr w.ip
      · exact Or.inr w.iq)
  have hcB := TerminalInheritance.cross_free ht.inheritTerm h.earlier ha hf.1 hb
    (by omega) (by omega) (by omega) w.right w.rB mr (by
      intro t ht mt
      rcases (w.marksB t ht).mp mt with h'|rfl
      · exact Or.inl h'
      · exact Or.inr w.irs)
  have lowA := hl (hF.component w.left) hcA (by omega)
  have lowB := hl (hF.component w.right) hcB (by omega)
  have hpA : ¬ U A ≤ 0 := fun hh => prescribe_pair_iff.mp (lowA.pair hh w.yA w.pA) w.ip
  have hpB : ¬ U B ≤ 0 := fun hh => prescribe_pair_iff.mp (lowB.pair hh w.rB w.sB) w.irs
  have hwA := weight_three_points w.yA w.pA w.qA bp bq pq mb mp mq
  have hwB := (hb.component w.right).two_le_weight
  rw [ncomp_of_mem_comps w.right,weight_restrict] at hwB
  have hsum := (h.earlier.components_budget hF hb (by omega) w.left w.right w.ne).trans huF
  rw [Excess_eq,Excess_eq,ncomp_of_mem_comps w.left,ncomp_of_mem_comps w.right] at hsum
  have A' : LowSide A H.card (H.card + 1) :=
    ⟨h.earlier,hl,ht,hF.component w.left,hcA,by omega,by omega,by omega⟩
  have B' : LowSide B H.card (H.card + 1) :=
    ⟨h.earlier,hl,ht,hF.component w.right,hcB,by omega,by omega,by omega⟩
  have db := Cross.deg_at_mark ha hf.1 w.left w.yA mb
  have dp := Cross.deg_at_mark ha hf.1 w.left w.pA mp
  have dq := Cross.deg_at_mark ha hf.1 w.left w.qA mq
  have edge := A'.triangle w.yA w.pA w.qA db dp dq pq w.ip w.iq
  have leaf := A'.centre edge db w.ip w.iq
  have hs := h.earlier.available_of_U ha hc.free (by omega) (by omega) va
  have heq := (available_iff ha.inA).mp hs
  refine ⟨h.allowed,da,noac,star,w.ne,?_,?_,A',B',by omega,edge,leaf,dp,dq,
    Cross.deg_at_mark ha hf.1 w.right w.rB mr,
    Cross.deg_at_mark ha hf.1 w.right w.sB ms,w.rB,w.sB,w.irs⟩
  · rw [← del_del_eq]; exact w.components
  · rw [← del_del_eq,hc.tau_eq,heq]

theorem exists_of [Infinite α] (h : Minimum H) (hcd : CubicDeletion H)
    (hl : Low α H.card (H.card + 1)) (ht : SmallTools α H.card (H.card + 1))
    (dv : deg H v = 2) (h1 : ({v,a,b} : Finset α) ∈ H) (h2 : ({v,c,d} : Finset α) ∈ H)
    (he : ({v,a,b} : Finset α) ≠ {v,c,d}) (da : deg H a = 3) (dc : deg H c = 3)
    (hn : ¬ (adjGraph H).Adj a c) : ∃ A B p q r s, Wing H v a b c A B p q r s := by
  obtain ⟨va,vb,ab⟩ := triple_ne h.allowed.inA.1 h1
  obtain ⟨vc,_,_⟩ := triple_ne h.allowed.inA.1 h2
  have ac : a ≠ c := by
    intro heq
    apply he
    exact eq_of_two_common h.allowed.inA.1 h1 h2 va (by simp) (by simp) (by simp) (by simp [heq])
  have noac : ∀ e ∈ H, a ∈ e → c ∉ e := fun e he ha hc =>
    hn (adj_iff_incident.mpr ⟨ac,e,he,ha,hc⟩)
  have he' : ({v,a,b} : Finset α) ∈ del H {c} :=
    Finset.mem_filter.mpr ⟨h1,Finset.disjoint_singleton_right.mpr (noac _ h1 (by simp))⟩
  have dvd := Cross.incident_deg h.allowed.inA h2 (by simp) (by simp) vc.symm
  have dv1 : deg (del H {c}) v = 1 := by omega
  have hc := hcd c dc
  have hm := hc.card_eq
  obtain ⟨A,B,p,q,r,s,w⟩ := h.earlier.crossed hl (h.allowed.mono (del_subset H {c}))
    hc.free (by omega) (by omega) hc.potential he' (by simp) (by simp) (by simp)
    vb ab dv1 ((no_loss noac).trans da)
  exact ⟨A,B,p,q,r,s,from_cross h hc hl ht da noac dv1 w⟩

end Wing
end PA757
