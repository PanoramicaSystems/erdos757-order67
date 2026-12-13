import Waivers
/- Every nonadjacent pair has a name. Two reviewed demands plus either of two more points.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

variable {low : Bool} {log : Grid}

structure Given (H : sys) (low : Bool) (e : link) : Prop where
  card : e.card = 2
  sub : e ⊆ verts H
  free : ∀ x ∈ e, ∀ y ∈ e, ¬ (adjGraph H).Adj x y
  select : ∀ x ∈ e, low → deg H x ≤ 2

theorem Given.ne (q : Given H low u) (d : Disjoint u v) : u ≠ v := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < u.card by rw [q.card];decide)
  exact fun eq => Finset.disjoint_left.mp d hx (eq ▸ hx)

theorem panel_iff (c : Chart H G n f) (m : G.length = H.card) (hi : i < n) :
    panel G low i = true ↔ (low → deg H (f i) ≤ 2) := by
  cases low <;> simp [panel,c.degree m hi]

theorem Given.row (q : Given H low u) (c : Chart H G n f) (m : G.length = H.card) :
    ∃ e ∈ requests G n low, put f e = u := by
  obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp q.card
  obtain ⟨i,hi,rfl⟩ := c.point (q.sub (show x ∈ u by simp [eq]))
  obtain ⟨j,hj,rfl⟩ := c.point (q.sub (show y ∈ u by simp [eq]))
  have aux {i j : ℕ} (sm : i < j) (hj : j < n) (eq : u = {f i,f j}) :
      [i,j] ∈ requests G n low := by
    have hi := sm.trans hj
    have ui : f i ∈ u := by simp [eq]
    have uj : f j ∈ u := by simp [eq]
    have ok : openPair G i j := (c.open_iff hi hj).mpr
      (fun sh => q.free _ ui _ uj (sh.adj (fun h => sm.ne (c.same hi hj h))))
    have pi := (panel_iff c m hi (low:=low)).mpr (q.select _ ui)
    have pj := (panel_iff c m hj (low:=low)).mpr (q.select _ uj)
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,(Bool.and_eq_true ..).mpr
        ⟨decide_eq_true sm,ok⟩⟩,rfl⟩⟩,by simp [pi,pj]⟩
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg f e)) with h|h
  · exact ⟨_,aux h hj eq,by simp [eq]⟩
  rw [Finset.pair_comm] at eq
  exact ⟨_,aux h hi eq,by simp [eq]⟩

theorem testTwo.clear (c : Chart H G n f) (he : e ∈ requests G n low) (hr : r ∈ requests G n low)
    (ok : testTwo n G low w log e r) (d : Disjoint (put f e) (put f r))
    (a : LegalTwo H log (put f e) (put f r)) : wide n G low w e r := by
  simp only [testTwo,Bool.or_eq_true,bne_iff_ne] at ok
  rcases ok with (hit|h)|waive
  · exact (Finset.not_disjoint_iff_nonempty_inter.mpr (bits_meet hit) d).elim
  · exact h
  exact (waived.deny c waive a
    (fun _ h => within (candidates_small n G) (List.mem_filter.mp he).1 h)
    (fun _ h => within (candidates_small n G) (List.mem_filter.mp hr).1 h)).elim

theorem reviewed.solve (c : Chart H G n f) (m : G.length = H.card)
    (b : book n t G w) (s : t ≤ tau H) (len : n ≤ w.length) (test : reviewed n G low w log)
    (p : Given H low u) (q : Given H low v) (d : Disjoint u v) (a : LegalTwo H log u v)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (ne : x ≠ y)
    (sx : low → deg H x ≤ 2) (sy : low → deg H y ≤ 2)
    (xu : x ∉ u) (xv : x ∉ v) (yu : y ∉ u) (yv : y ∉ v) :
    CanMeet H {u,v,{x,y}} := by
  obtain ⟨i,hi,rfl⟩ := c.point hx
  obtain ⟨j,hj,rfl⟩ := c.point hy
  obtain ⟨e,he,rfl⟩ := p.row c m
  obtain ⟨r,hr,rfl⟩ := q.row c m
  have pi := (panel_iff c m hi (low:=low)).mpr sx
  have pj := (panel_iff c m hj (low:=low)).mpr sy
  have ni : i ≠ j := fun e => ne (congrArg f e)
  have se : ∀ k ∈ e, k < n := fun _ h => within (candidates_small n G) (List.mem_filter.mp he).1 h
  have sr : ∀ k ∈ r, k < n := fun _ h => within (candidates_small n G) (List.mem_filter.mp hr).1 h
  have off {e : Row} {i} (no : f i ∉ put f e) : i ∉ e := fun h => no (put_mem.mpr ⟨_,h,rfl⟩)
  rcases checkPairs.order test he hr (fun h => p.ne d (congrArg (put f) h)) with u|u
  · exact wide.serve c b s len (testTwo.clear c he hr u d a) se sr hi hj ni pi pj
      (off xu) (off xv) (off yu) (off yv)
  rw [Finset.insert_comm]
  exact wide.serve c b s len (testTwo.clear c hr he u d.symm a.swap) sr se hi hj ni pi pj
    (off xv) (off xu) (off yv) (off yu)

#print axioms reviewed.solve
end PA757.Review.Tables
