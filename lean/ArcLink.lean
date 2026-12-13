import ArcParity
/- Cut-freeness and linearity of the extension, adapted from CycleLink and CycleJoin.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys}
  {x y z w u v a b c d p q r t : ℝ} {e f g : link}

variable {A B : sys} {m : ℝ → ℕ}

theorem two_marks (h : Sufficient H m) (he : e ∈ A) (hf : f ∈ A)
    (ha : ∀ t, 0 < m t → t ∈ e ∨ t ∈ f) (hb : B.Nonempty)
    (hd : Disjoint A B) (hu : A ∪ B = insert e (insert f H)) :
    2 ≤ (verts A ∩ verts B).card := by
  have hs : B ⊆ H := by
    intro g hg
    have h' := Finset.mem_union_right A hg
    rw [hu] at h'
    rcases Finset.mem_insert.mp h' with rfl|h'
    · exact (Finset.disjoint_left.mp hd he hg).elim
    rcases Finset.mem_insert.mp h' with rfl|h'
    · exact (Finset.disjoint_left.mp hd hf hg).elim
    exact h'
  have hsub : H \ B ⊆ A := by
    intro g hg
    obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp hg
    have h' : g ∈ A ∪ B := by rw [hu]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hg)
    exact (Finset.mem_union.mp h').resolve_right hn
  refine (h.2 B hs hb).trans (Finset.card_le_card ?_)
  intro t ht
  obtain ⟨ht,hor⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_inter.mpr ⟨?_,ht⟩
  rcases hor with h'|h'
  · exact (ha _ h').elim (mem_verts_of_mem he) (mem_verts_of_mem hf)
  · exact verts_mono hsub h'

theorem split_point (hc : Connected H) (hd : Disjoint A B) (hs : H ⊆ A ∪ B)
    (ha : a ∈ verts H) (ha' : a ∈ verts A)
    (hb : b ∈ verts H) (hb' : b ∈ verts B) :
    ∃ t ∈ verts H, t ∈ verts A ∩ verts B := by
  have hu : H ∩ A ∪ H ∩ B = H := by
    rw [← Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr hs]
  rcases (H ∩ A).eq_empty_or_nonempty with h|h
  · rw [h, Finset.empty_union] at hu
    have hb'' : H ⊆ B := hu ▸ (show H ∩ B ⊆ B from Finset.inter_subset_right)
    exact ⟨a,ha,Finset.mem_inter.mpr ⟨ha',verts_mono hb'' ha⟩⟩
  rcases (H ∩ B).eq_empty_or_nonempty with k|k
  · rw [k,Finset.union_empty] at hu
    have ha'' : H ⊆ A := hu ▸ (show H ∩ A ⊆ A from Finset.inter_subset_right)
    exact ⟨b,hb,Finset.mem_inter.mpr ⟨verts_mono ha'' hb,hb'⟩⟩
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (hc.2 _ _ h k
    (hd.mono Finset.inter_subset_right Finset.inter_subset_right) hu)
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp ht
  exact ⟨t, verts_mono Finset.inter_subset_left h1, Finset.mem_inter.mpr
    ⟨verts_mono Finset.inter_subset_right h1, verts_mono Finset.inter_subset_right h2⟩⟩


theorem split_marks (hc : Connected H) (hw : w ∉ verts H)
    (ha : a ∈ verts H) (hb : b ∈ verts H)
    (he : e ∈ A) (hf : f ∈ B) (hae : a ∈ e) (hbf : b ∈ f)
    (hwe : w ∈ e) (hwf : w ∈ f) (hd : Disjoint A B) (hs : H ⊆ A ∪ B) :
    2 ≤ (verts A ∩ verts B).card := by
  obtain ⟨t,ht,ht'⟩ := split_point hc hd hs ha (mem_verts_of_mem he hae)
    hb (mem_verts_of_mem hf hbf)
  exact Finset.one_lt_card.mpr ⟨t,ht',w,Finset.mem_inter.mpr
    ⟨mem_verts_of_mem he hwe,mem_verts_of_mem hf hwf⟩, fun h => hw (h ▸ ht)⟩

theorem link_free (hc : Connected H) (hs : Sufficient H m)
    (hw : w ∉ verts H) (ha : a ∈ verts H) (hb : b ∈ verts H)
    (hae : a ∈ e) (hbf : b ∈ f) (hwe : w ∈ e) (hwf : w ∈ f)
    (hm : ∀ t, 0 < m t → t ∈ e ∨ t ∈ f) :
    CutFree (insert e (insert f H)) := by
  refine ⟨Finset.insert_nonempty _ _,?_⟩
  intro A B hA hB hd hu
  have he : e ∈ A ∪ B := by rw [hu]; simp
  have hf : f ∈ A ∪ B := by rw [hu]; simp
  have hsub : H ⊆ A ∪ B := by
    rw [hu]
    exact Finset.Subset.trans (Finset.subset_insert f H) (Finset.subset_insert _ _)
  rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hf with hf|hf
  · exact two_marks hs he hf hm hB hd hu
  · exact split_marks hc hw ha hb he hf hae hbf hwe hwf hd hsub
  · exact split_marks hc hw hb ha hf he hbf hae hwf hwe hd hsub
  · rw [Finset.inter_comm]
    exact two_marks hs he hf hm hA hd.symm ((Finset.union_comm _ _).trans hu)

namespace Gap
theorem cutFree (j : Gap H x y z)
    (hw : w ∉ verts (room H x y z)) : CutFree (j.joined w) := by
  have hp : j.L.p ∈ j.L.anchors := Finset.mem_union_right _ (by simp [Wing.Q])
  have hu : j.L.u ∈ j.L.anchors := Finset.mem_union_left _ (by simp [Wing.P])
  apply link_free j.conn j.sufficient hw (j.survives hp) (j.survives hu)
    (by simp) (by simp) (by simp) (by simp)
  intro t ht
  rw [j.L.marked] at ht
  simp only [Wing.anchors,Wing.P,Wing.Q,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton] at ht ⊢
  tauto

end Gap


theorem deg_insert_le (H : sys) (e : link) (t : ℝ) :
    deg (insert e H) t ≤ deg H t + if t ∈ e then 1 else 0 := by
  by_cases h : e ∈ H
  · rw [Finset.insert_eq_of_mem h]
    omega
  exact (deg_insert_fresh h _).le

namespace Gap
theorem marks4 (j : Gap H x y z) :
    j.L.u ∈ j.L.anchors ∧ j.L.v ∈ j.L.anchors ∧
    j.L.p ∈ j.L.anchors ∧ j.L.h ∈ j.L.anchors := by
  simp [Wing.anchors,Wing.P,Wing.Q]

theorem old4 (j : Gap H x y z) :
    j.L.u ∈ verts (room H x y z) ∧ j.L.v ∈ verts (room H x y z) ∧
    j.L.p ∈ verts (room H x y z) ∧ j.L.h ∈ verts (room H x y z) := by
  obtain ⟨a,b,c,d⟩ := j.marks4
  exact ⟨j.survives a,j.survives b,j.survives c,j.survives d⟩

theorem joinedA (j : Gap H x y z) (hw : w ∉ verts (room H x y z))
    (hn : ¬ (adjGraph (room H x y z)).Adj j.L.p j.L.h) : InA (j.joined w) := by
  obtain ⟨hu,hv,hp,hh⟩ := j.old4
  have huv := (triple_ne j.s.L j.L.far).2.2
  have hph := unequal_deg j.L.dp j.L.outside.db
  refine ⟨join_isL3 j.allowed.inA.1 hw hu hv hp hh huv hph
    (fun h => j.L.disj j.s (Or.inl rfl) (.inr h)) (unequal_deg j.L.du j.L.outside.db)
    (fun h => j.L.disj j.s (Or.inr rfl) (.inr h)) (unequal_deg j.L.dv j.L.outside.db)
    ?_ (fun _ he h => hn (inc he h.1 h.2 hph)), j.freeF7 hw⟩
  rintro e he ⟨hu,hv⟩
  have h := eq_of_two_common j.s.L (rmSub _ _ _ _ he) j.L.far huv hu hv (by simp) (by simp)
  exact noX he (by rw [h]; simp)

theorem joinedDeg (j : Gap H x y z) (t w : ℝ) :
    deg (j.joined w) t ≤ deg (room H x y z) t +
      (if t ∈ ({j.L.u,j.L.v,w} : link) then 1 else 0) +
      (if t ∈ ({j.L.p,j.L.h,w} : link) then 1 else 0) :=
  (deg_insert_le _ _ _).trans (Nat.add_le_add_right (deg_insert_le _ _ _) _)

theorem degW (j : Gap H x y z) (hw : w ∉ verts (room H x y z)) :
    deg (j.joined w) w ≤ 2 := by
  have h := j.joinedDeg w w
  simpa [deg_zero_of_not_mem hw] using h

theorem joinedSub (j : Gap H x y z) (hw : w ∉ verts (room H x y z)) :
    Subcubic (j.joined w) := by
  intro i
  by_cases hi : i = w
  · rw [hi]; exact (j.degW hw).trans (by decide)
  have h := j.joinedDeg i w
  have hp : i ∈ ({j.L.u,j.L.v,w} : link) ↔ i ∈ j.L.P := by simp [hi,Wing.P]
  have hq : i ∈ ({j.L.p,j.L.h,w} : link) ↔ i ∈ j.L.Q := by simp [hi,Wing.Q]
  split at h <;> split at h
  next h1 h2 =>
    exact (Finset.disjoint_left.mp (j.L.endpoints j.s) (hp.mp h1) (hq.mp h2)).elim
  next h1 _ =>
    have := j.degreeUpper (Finset.mem_union_left _ (hp.mp h1))
    omega
  next _ h2 =>
    have := j.degreeUpper (Finset.mem_union_right _ (hq.mp h2))
    omega
  next =>
    have := j.allowed.subcubic i
    omega


theorem joinedN (j : Gap H x y z) (w : ℝ) :
    (verts (j.joined w)).card ≤ (verts (room H x y z)).card + 1 := by
  obtain ⟨hu,hv,hp,hh⟩ := j.old4
  have h : verts (j.joined w) ⊆ insert w (verts (room H x y z)) := by
    rw [joined,verts_insert,add_leaf_verts hu hv]
    exact Finset.union_subset
      (Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem hp,Finset.insert_subset_iff.mpr
        ⟨Finset.mem_insert_of_mem hh,Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩⟩)
      (Finset.Subset.refl _)
  exact (Finset.card_le_card h).trans (Finset.card_insert_le _ _)

theorem joinedM (j : Gap H x y z) (w : ℝ) :
    (j.joined w).card ≤ (room H x y z).card + 2 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)

theorem joinedTau (j : Gap H x y z) (hw : w ∉ verts (room H x y z)) :
    tau (room H x y z) + 1 ≤ tau (j.joined w) :=
  join_tau j.allowed.inA.edges_nonempty hw
    (j.cross (by simp [Wing.P]) (by simp [Wing.Q]))
    (j.cross (by simp [Wing.P]) (by simp [Wing.Q]))
    (j.cross (by simp [Wing.P]) (by simp [Wing.Q]))
    (j.cross (by simp [Wing.P]) (by simp [Wing.Q]))


end Gap

#print axioms Gap.joinedA
end PA757.Review.Psi.Rings

