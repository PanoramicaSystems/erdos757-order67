import OnSides
/- The requests after shifting the mark i to q. One more position
   on the support, j, is reserved but not requested.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {R H L F D W C : sys} {e f X I S Y : link} {i j p q x y : ℝ} {b : ℝ → ℕ} {M N : ℕ}

theorem group_marks (h : S ⊆ verts H) (hx : X ⊆ S) (hy : Y ⊆ S) (dis : Disjoint X Y) :
    UsesMarks H (pins S) (insert X (Y.image fun z => ({z}:link))) := by
  have hold := singleton_demands_marked (hy.trans h) (b:=pins S)
    (fun z hz => pins_pos.mpr (hy hz))
  refine ⟨by rw [verts_insert]; exact Finset.union_subset (hx.trans h) hold.onVerts,?_⟩
  intro z hz
  by_cases hn : z ∈ X
  · have hh : ∀ e ∈ insert X (Y.image fun z => ({z}:link)), z ∈ e → e = X := by
      intro e he hv
      rcases Finset.mem_insert.mp he with h|h
      · exact h
      obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp h
      exact (Finset.disjoint_left.mp dis hn (Finset.mem_singleton.mp hv ▸ hv')).elim
    have h1 : pins S z = 1 := by simp [pins,hx hn]
    rw [h1]
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨he,hze⟩ := Finset.mem_filter.mp he
    obtain ⟨hf,hzf⟩ := Finset.mem_filter.mp hf
    exact (hh _ he hze).trans (hh _ hf hzf).symm
  apply le_trans _ (hold.count z hz)
  apply Finset.card_le_card
  intro e he
  obtain ⟨he,hze⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp he).resolve_left (fun eq => hn (eq ▸ hze)),hze⟩

theorem add_short (sh : Short F W (capacity b)) (one : capacity b (compOf F q) = 1) :
    Short F (insert {q} W) (capacity b) := by
  by_cases hq : ({q}:link) ∈ W
  · rwa [Finset.insert_eq_of_mem hq]
  have sub : touched F (insert {q} W) ⊆ insert (compOf F q) (touched F W) := by
    intro C hc
    obtain ⟨e,he,hC⟩ := touch_iff.mp hc
    rcases Finset.mem_insert.mp he with rfl|he
    · exact Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp (singleton_meeting_pieces _ _ hC)))
    exact Finset.mem_insert_of_mem (met_from_touch he hC)
  unfold Short at *
  rw [Finset.card_insert_of_notMem hq]
  apply lt_of_le_of_lt (Finset.sum_le_sum_of_subset (f:=capacity b) sub)
  by_cases hh : compOf F q ∈ touched F W
  · rw [Finset.insert_eq_of_mem hh]; exact sh.trans_le (Nat.le_succ _)
  rw [Finset.sum_insert hh,one]
  exact (Nat.add_comm _ _).trans_lt (Nat.succ_lt_succ sh)

theorem add_bad (bad : ¬ Works F W) : ¬ Works F (insert e W) := by
  rintro ⟨a,h,u⟩
  exact bad ⟨a,h,fun f hf => u _ (Finset.mem_insert_of_mem hf)⟩

theorem on_piece (sp : Splits H b F) (he : e ∈ H) (hq : q ∈ e) (dq : deg H q = 1)
    (hc : C ∈ comps F) (qC : q ∈ verts C) : e ∈ C ∧ deg C q = 1 := by
  have sub := (isClosedIn_of_mem_comps hc).1.trans sp.sub
  obtain ⟨f,hf,hqf⟩ := in_verts_iff.mp qC
  exact ⟨leaf_only dq he hq (sub hf) hqf ▸ hf,
    le_antisymm ((deg_mono sub q).trans dq.le) (one_le_deg qC)⟩

theorem leaf_one (sp : Splits H b F) (he : e ∈ H) (hq : q ∈ e) (dq : deg H q = 1)
    (hj : j ∈ e) (ne : q ≠ j) (bq : 0 < b q) (bj : 0 < b j) :
    capacity (remark H F b) (compOf F q) = 1 ∧ j ∈ verts (compOf F q) := by
  have qf : q ∈ verts F := sp.verts_eq.symm ▸ mem_verts_of_mem he hq
  have hc : compOf F q ∈ comps F := mem_comps.mpr ⟨q,qf,rfl⟩
  have qc := mem_verts_compOf qf
  obtain ⟨ec,d⟩ := on_piece sp he hq dq hc qc
  have jc := mem_verts_of_mem ec hj
  have jf := verts_mono (isClosedIn_of_mem_comps hc).1 jc
  exact ⟨cap_bad.mpr ⟨q,qc,j,jc,surviving_mark qf bq,surviving_mark jf bj,
    leaf_incomp d ec hq hj ne⟩,jc⟩

theorem same_touch (h : ({q}:link) ∈ W) (jf : j ∈ verts (compOf F q)) (qf : q ∈ verts F) :
    touched F (insert {j} W) = touched F W := by
  apply Finset.Subset.antisymm
  · intro C hc
    obtain ⟨e,he,hC⟩ := touch_iff.mp hc
    rcases Finset.mem_insert.mp he with rfl|he
    · have hh : compOf F q ∈ comps F := mem_comps.mpr ⟨q,qf,rfl⟩
      have eq := (Finset.mem_singleton.mp (singleton_meeting_pieces _ _ hC)).trans
        (vertex_comp_unique hh jf)
      rw [eq]
      exact met_from_touch h (meeting_of_mem hh (Finset.mem_singleton_self q) (mem_verts_compOf qf))
    exact met_from_touch he hC
  intro C hc
  obtain ⟨e,he,hC⟩ := touch_iff.mp hc
  exact met_from_touch (Finset.mem_insert_of_mem he) hC

namespace Change
variable (h : Change R L I i j p q b)
include h

theorem rest : (I \ {i,j}).card + 2 = I.card := by
  have hsub := Finset.insert_subset_iff.mpr ⟨h.left,Finset.singleton_subset_iff.mpr h.right⟩
  have := Finset.card_sdiff_add_card_eq_card hsub
  rwa [Finset.card_pair h.ne.1] at this

theorem groups (hx : X = I \ {i,j}) :
    UsesMarks L (pins (insert q ((insert p I).erase i))) (insert {j} (insert X (singles p q))) := by
  have hs : insert q ((insert p I).erase i) ⊆ verts L := Finset.insert_subset_iff.mpr
    ⟨mem_verts_of_mem h.edge (by simp),(Finset.erase_subset _ _).trans h.sub⟩
  have sx : X ⊆ insert q ((insert p I).erase i) := by
    rw [hx]
    intro z hz
    obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun eq => hn (by simp [eq]),Finset.mem_insert_of_mem hv⟩)
  have sy : ({j,p,q}:link) ⊆ insert q ((insert p I).erase i) := by
    simp [Finset.insert_subset_iff,h.ne.1.symm,h.right,h.ne.2.1.symm]
  have dis : Disjoint X ({j,p,q}:link) := by
    rw [hx]
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz'
    rcases hz' with rfl|rfl|rfl
    · exact hn (by simp)
    · exact h.outside hv
    · exact h.away hv rfl
  have hh := group_marks hs sx sy dis
  rw [Finset.insert_comm]
  simpa [singles] using hh

theorem cannot_meet (sub : X ⊆ I) : ¬ CanMeet L (insert X (singles p q)) := by
  rintro ⟨T,ht,hd⟩
  have take : ∀ z, {z} ∈ insert X (singles p q) → z ∈ T := by
    intro z hz
    obtain ⟨u,hu⟩ := hd _ hz
    obtain ⟨hz',ht⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_singleton.mp hz' ▸ ht
  obtain ⟨x,hx⟩ := hd X (Finset.mem_insert_self _ _)
  obtain ⟨hx,hxt⟩ := Finset.mem_inter.mp hx
  exact h.cannot ht (take p (by simp [singles])) (take q (by simp [singles])) (sub hx) hxt

theorem pq_meet (sp : Splits L b' F) : CanMeet F (singles p q ∪ (L \ F)) := by
  obtain ⟨T,ht,hp,hq⟩ := h.keep_pq
  refine ⟨T,⟨fun _ he => ht.1 _ (sp.sub he),ht.2.trans sp.tau_eq.symm⟩,?_⟩
  intro e he
  rcases Finset.mem_union.mp he with he|he
  · simp only [singles,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact ⟨p,Finset.mem_inter.mpr ⟨by simp,hp⟩⟩
    exact ⟨q,Finset.mem_inter.mpr ⟨by simp,hq⟩⟩
  exact ht.1 e (Finset.mem_sdiff.mp he).1

end Change
#print axioms Change.groups
end PA757.Review.Psi
