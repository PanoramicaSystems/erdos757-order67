import Through
/- Removing the selected degree-two mark, after dropping one copy
   of the repeated leaf mark. This gives six occurrences at cost ≤225.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H C : sys} {d b : ℝ → ℕ} {e f g I X : link} {x y z a : ℝ} {M N : ℕ}

theorem nonadj_deg (ne : x ≠ y) (no : ¬ (adjGraph H).Adj x y) :
    deg (del H {x}) y = deg H y := by
  apply le_antisymm (deg_mono (del_subset _ _) _)
  apply Finset.card_le_card
  intro e he
  obtain ⟨he,hy⟩ := Finset.mem_filter.mp he
  have hn : x ∉ e := fun hx => no (adj_iff_incident.mpr ⟨ne,e,he,hx,hy⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he,by simp [hn]⟩,hy⟩

theorem Light.avail_leaf (l : Light M N) (he : Prior M) (a : Allowed H)
    (s : Sufficient H b) (hm : H.card < M) (hn : H.card < N) (price : cost H b ≤ 229)
    (dy : deg H y = 1) (by' : 0 < b y) : AllAvail H := by
  intro x hx
  by_contra h
  have hh := avail_cost he a s hm.le hx h
  have := one_le_deg hx
  have ne : x ≠ y := by intro h; subst x; omega
  have hy : y ∈ verts H := mem_verts_of_deg_pos (by omega)
  have hy' := survives_delete hy ne (by omega)
  have := one_le_deg hy'
  have hs := del_strict hx
  have := deg_mono hs.1 y
  have hh' := cost_bad a.inA hx h b
  dsimp only at hh'
  have := Finset.card_lt_card hs
  have := l.leaf he (a.mono hs.1) (s.remark hs.1) (by omega) (by omega)
    (show deg (del H {x}) y = 1 by omega)
  omega

theorem Shed.light_marks (s : Shed K R e I d) :
    Sufficient R (pins I) ∧ LowMarks R (pins I) := by
  have sp := remark_pins s.s (fun t _ ht => s.pos t ht)
  rw [Finset.inter_eq_right.mpr s.sub] at sp
  exact ⟨sp,fun t _ ht => s.low t (pins_pos.mp ht)⟩

theorem Shed.deletion (s : Shed K R e I d) (hx : x ∈ I) (dx : deg R x = 2) (h3 : I.card = 3) :
    let T := del R {x}
    let b := remark R T (pins I)
    tau K = tau T + 2 ∧ K.card = T.card + 5 ∧
      (verts K).card = (verts T).card + 4 + (isolates R {x}).card ∧
      J K ≤ J T + 1 + (isolates R {x}).card ∧
      cost T b + 205*(isolates R {x}).card ≤ val K + 173 := by
  let T := del R {x}
  have sub : T ⊆ R := del_subset R {x}
  have hc := s.sub hx
  have ht : tau T = tau R := tau_del_of_forced s.a.inA.edges_nonempty
    (fun U hu h => s.cold x hx ⟨U,hu,h⟩)
  have hm : R.card = T.card + 2 := by rw [card_eq_card_del_add_deg R x,dx]
  have hv := card_verts_eq_del (Finset.singleton_subset_iff.mpr hc)
  rw [Finset.card_singleton] at hv
  have hsub : ((verts K \ verts T) \ insert x e) ⊆ isolates R {x} := by
    intro v hh
    obtain ⟨hh,hx'⟩ := Finset.mem_sdiff.mp hh
    obtain ⟨vk,vt⟩ := Finset.mem_sdiff.mp hh
    simp only [Finset.mem_insert,not_or] at hx'
    have vr : v ∈ verts R := by
      by_contra h
      exact hx'.2 (s.gone ▸ (Finset.mem_sdiff.mpr ⟨vk,h⟩ : v ∈ verts K \ verts R))
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨vr,vt⟩,by simp [hx'.1]⟩
  have hj : J K ≤ J T + 1 + (isolates R {x}).card :=
    ((s.common hx).any_loss (sub.trans s.small)).trans (Nat.add_le_add_left (Finset.card_le_card hsub) _)
  have hw := weight_del_le s.a.inA (Finset.singleton_subset_iff.mpr hc) (pins I)
  rw [Finset.sum_singleton,show pins I x = 1 by simp [pins,hx],pins_card,
    Finset.inter_eq_right.mpr s.sub,h3,single_loss_eq,dx] at hw
  have := s.size
  have := s.vertices
  have := s.drop
  dsimp only [T] at *
  refine ⟨by omega,by omega,by omega,hj,?_⟩
  rw [val_eq]
  unfold cost
  omega

theorem Shed.clean (s : Shed K R e I d) (l : Light M N) (he : Prior M) (m : K.card ≤ M)
    (n : K.card ≤ N) (v : val K ≤ 52) (g : Marks R I) (h3 : I.card = 3)
    (hx : x ∈ I) (dx : deg R x = 2) :
    (isolates R {x}).card = 0 ∧ ∃ u ∈ I.erase x, deg (del R {x}) u = 1 := by
  obtain ⟨u,hu,_,du⟩ := s.dup h3
  have ne : x ≠ u := by intro h; subst x; omega
  have leaf := (nonadj_deg ne (g.sep _ hx _ hu ne)).trans du
  have hs := del_subset R {x}
  obtain ⟨_,sz,_,_,price⟩ := s.deletion hx dx h3
  have := l.leaf he (s.a.mono hs) (s.light_marks.1.remark hs) (by omega) (by omega) leaf
  exact ⟨by omega,u,Finset.mem_erase.mpr ⟨ne.symm,hu⟩,leaf⟩

theorem Shed.triple_size (s : Shed K R e I d) (h3 : I.card = 3) (hx : x ∈ I)
    (dx : deg R x = 2) (iso : (isolates R {x}).card = 0) :
    weight (del R {x}) (remark R (del R {x}) (pins I)) = 6 := by
  have h := weight_del_exact s.a.inA (s.sub hx) (pins I) iso
  rw [pins_card,Finset.inter_eq_right.mpr s.sub,h3,show pins I x = 1 by simp [pins,hx],dx] at h
  omega

#print axioms Shed.deletion
#print axioms Shed.clean
end PA757.Review.Psi
