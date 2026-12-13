module

public import CycleParity

/-! Pan Arabica Systems. Cut-freeness of the two-edge join, via edge partitions. -/
@[expose] public section
open E757
namespace PA757.Cycles
variable {α : Type*} [DecidableEq α] {H : System α}
  {x y z w u v a b c d p q r t : α} {e f g : Finset α}

variable {A B : System α} {m : α → ℕ}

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
theorem cutFree [Infinite α] (j : Gap H x y z) (hl : Low α H.card (H.card+1))
    (hw : w ∉ verts (room H x y z)) : CutFree (j.joined w) := by
  have hp : j.L.p ∈ j.L.anchors := Finset.mem_union_right _ (by simp [Wing.Q])
  have hu : j.L.u ∈ j.L.anchors := Finset.mem_union_left _ (by simp [Wing.P])
  apply link_free (j.conn hl) j.sufficient hw (j.survives hp) (j.survives hu)
    (by simp) (by simp) (by simp) (by simp)
  intro t ht
  rw [j.L.marked] at ht
  simp only [Wing.anchors,Wing.P,Wing.Q,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton] at ht ⊢
  tauto

end Gap
end PA757.Cycles

