import ArcRoom
/- The four surviving marks and their sufficiency from CycleTerminals.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys}
  {x y z w u v a b c d p q r t : ℝ} {e f g : link}

namespace Wing
variable (i : Wing H x y)

noncomputable abbrev P (i : Wing H x y) : link := {i.u,i.v}
noncomputable abbrev Q (i : Wing H x y) : link := {i.p,i.h}
noncomputable abbrev anchors (i : Wing H x y) : link := i.P ∪ i.Q
noncomputable def marks (i : Wing H x y) (t : ℝ) : ℕ := if t ∈ i.anchors then 1 else 0

theorem endpoints (i : Wing H x y) (s : Frame H) : Disjoint i.P i.Q := by
  apply Finset.disjoint_left.mpr
  intro t ht ht'
  simp only [P,Q,Finset.mem_insert,Finset.mem_singleton] at ht ht'
  rcases ht' with he|he
  · exact i.disj s ht (.inr he)
  · rw [he] at ht
    exact ht.elim (unequal_deg i.du i.outside.db).symm (unequal_deg i.dv i.outside.db).symm

theorem count (i : Wing H x y) (s : Frame H) : i.anchors.card = 4 := by
  rw [anchors,Finset.card_union_of_disjoint (i.endpoints s),
    Finset.card_pair (triple_ne s.L i.far).2.2,Finset.card_pair (unequal_deg i.dp i.outside.db)]

theorem cubicP (i : Wing H x y) (ht : t ∈ i.P) : deg H t = 3 := by
  rcases Finset.mem_insert.mp ht with h|h
  · rw [h,i.du]
  · rw [Finset.mem_singleton.mp h,i.dv]

theorem nearX (i : Wing H x y) (s : Frame H) (ht : t ∈ i.anchors) : (adjGraph H).Adj x t := by
  obtain ⟨h1,h2,-⟩ := triple_ne s.L i.far
  simp only [anchors,P,Q,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with (h|h)|(h|h) <;> rw [h]
  · exact inc i.far (by simp) (by simp) h1
  · exact inc i.far (by simp) (by simp) h2
  · exact inc i.near (by simp) (by simp) (triple_ne s.L i.near).2.1
  · exact i.outside.flip.ax

theorem awayY (i : Wing H x y) (s : Frame H) (ht : t ∈ i.anchors) : y ≠ t := by
  rcases Finset.mem_union.mp ht with h|h
  · exact fun h' => i.disj s (by simpa [P] using h) (.inl h'.symm)
  · rcases Finset.mem_insert.mp h with h|h
    · rw [h]; exact (triple_ne s.L i.near).2.2
    · rw [Finset.mem_singleton.mp h]; exact unequal_deg i.arc.dy i.outside.db

theorem side (i : Wing H x y) (ht : t ∈ i.anchors) : deg H t = 3 ∨ t = i.h := by
  rcases Finset.mem_union.mp ht with h|h
  · exact .inl (i.cubicP h)
  · rcases Finset.mem_insert.mp h with h|h
    · exact .inl (h.symm ▸ i.dp)
    · exact .inr (Finset.mem_singleton.mp h)

@[simp] theorem marked (i : Wing H x y) : 0 < i.marks t ↔ t ∈ i.anchors := by
  unfold marks
  split <;> simp_all

end Wing

namespace Gap

theorem beyond (j : Gap H x y z) (ht : t ∈ j.L.anchors) : z ≠ t := by
  intro h
  exact j.far (h.symm ▸ j.L.nearX j.s ht)

theorem leaves (j : Gap H x y z) : ¬ (adjGraph H).Adj z j.L.h := by
  intro h
  obtain ⟨_,e,he,hz,hh⟩ := adj_iff_incident.mp h
  have d := j.L.outside.db
  rcases j.R.classify j.s he hz with he'|he'|he' <;> rw [he'] at hh
  · exact Finset.disjoint_left.mp j.outerDisj (by simp) hh
  · simp [(unequal_deg j.R.arc.dx d).symm, (unequal_deg j.R.arc.dy d).symm,
      (unequal_deg j.R.dp d).symm] at hh
  · simp [(unequal_deg j.R.arc.dx d).symm, (unequal_deg j.R.du d).symm,
      (unequal_deg j.R.dv d).symm] at hh

theorem offMiddle (j : Gap H x y z) (ht : t ∈ j.L.anchors) :
    t ∉ ({y,j.L.a,j.R.a} : link) := by
  rcases j.L.side ht with h|h
  · exact j.mid.not_mem h (j.L.awayY j.s ht)
  · have ha := (triple_ne j.s.L j.L.outside.edge).2.2
    have hb : j.L.h ≠ j.R.a := fun h => Finset.disjoint_left.mp j.outerDisj
      (show j.L.h ∈ _ by simp) (by rw [h]; simp)
    rw [h]
    simp [(unequal_deg j.mid.dx j.L.outside.db).symm, ha.symm, hb]

theorem anchorDegree (j : Gap H x y z) (ht : t ∈ j.L.anchors) :
    deg (del H {z}) t = deg (room H x y z) t + 1 := by
  obtain ⟨hne,e,he,hx,ht⟩ := adj_iff_incident.mp (j.L.nearX j.s ht)
  rw [j.keepsDegree (j.offMiddle (t := t) (by assumption))]
  exact neighbor_loss (j.s.root.a.inA.mono (del_subset _ _)).1
    (inc (mem_del_of_not_mem he (j.omitZ he hx)) hx ht hne)

theorem survives (j : Gap H x y z) (ht : t ∈ j.L.anchors) :
    t ∈ verts (room H x y z) := by
  have d := j.anchorDegree ht
  apply mem_verts_of_deg_pos
  rcases j.L.side ht with h|h
  · have := one_loss j.s.L (j.beyond ht)
    omega
  · rw [h,nonneighbor_loss (unequal_deg j.R.arc.dx j.L.outside.db) j.leaves,
      j.L.outside.db] at d
    rw [h]; omega

theorem degreeUpper (j : Gap H x y z) (ht : t ∈ j.L.anchors) :
    deg (room H x y z) t ≤ 2 := by
  have h := j.anchorDegree ht
  have h' := (j.s.root.a.mono (del_subset H {z})).subcubic t
  omega

theorem leafH (j : Gap H x y z) : deg (room H x y z) j.L.h = 1 := by
  have h := j.anchorDegree (t := j.L.h) (by simp [Wing.anchors,Wing.Q])
  rw [nonneighbor_loss (unequal_deg j.R.arc.dx j.L.outside.db) j.leaves,
    j.L.outside.db] at h
  omega

theorem lost (j : Gap H x y z) (he : e ∈ del H {z}) (hn : e ∉ room H x y z) :
    e = {x,j.L.a,j.L.h} ∨ e = {x,y,j.L.p} ∨ e = {x,j.L.u,j.L.v} ∨
    e = {y,j.L.a,j.R.a} := by
  by_cases h : x ∈ e
  · rcases j.L.classify j.s (del_subset _ _ he) h with h|h|h <;> tauto
  have he' := mem_del_of_not_mem he h
  have hy : y ∈ e := by
    by_contra hy
    exact hn (mem_del_of_not_mem he' hy)
  exact .inr (.inr (.inr (j.onlyY he' hy)))

theorem sufficient (j : Gap H x y z) : Sufficient (room H x y z) j.L.marks := by
  have hlt : room H x y z ⊂ del H {z} := Finset.ssubset_iff_subset_ne.mpr
    ⟨roomSub _ _ _ _,fun h => by have he := j.m_eq; rw [h] at he; omega⟩
  refine ⟨fun t ht => ite_eq_right (fun h => ht (j.survives h)),?_⟩
  intro A ha hn
  refine ((j.dropZ.free.remark hlt).2 A ha hn).trans (Finset.card_le_card ?_)
  intro t ht
  obtain ⟨hta,ht⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨hta,ht.imp_left ?_⟩
  have hv := verts_mono ha hta
  rw [remark_apply hv,Pi.zero_apply,Nat.zero_add,deg_mem_iff,j.L.marked]
  intro hm
  obtain ⟨e,he,ht⟩ := in_verts_iff.mp hm
  obtain ⟨h1,h2,h3,h4⟩ := j.outsideRoom hv
  obtain ⟨he,he'⟩ := Finset.mem_sdiff.mp he
  rcases j.lost he he' with h|h|h|h <;> rw [h] at ht <;>
    simp only [Wing.anchors,Wing.P,Wing.Q,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton] at ht ⊢ <;> tauto

theorem weightEq (j : Gap H x y z) : weight (room H x y z) j.L.marks = 4 := by
  have h : (verts (room H x y z)).filter (· ∈ j.L.anchors) = j.L.anchors := by
    ext t
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨j.survives h,h⟩⟩
  rw [weight]
  unfold Wing.marks
  rw [← Finset.card_filter,h,j.L.count j.s]

end Gap

#print axioms Gap.weightEq
end PA757.Review.Psi.Rings

