module

public import CycleLink
public import FreshEdge

/-! Pan Arabica Systems. The join decreases U by at least eleven. -/
@[expose] public section
open E757
namespace PA757.Cycles
variable {α : Type*} [DecidableEq α] {H : System α}
  {x y z w u v a b c d p q r t : α} {e f g : Finset α}

theorem deg_insert_le (H : System α) (e : Finset α) (t : α) :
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

theorem joinedDeg (j : Gap H x y z) (t w : α) :
    deg (j.joined w) t ≤ deg (room H x y z) t +
      (if t ∈ ({j.L.u,j.L.v,w} : Finset α) then 1 else 0) +
      (if t ∈ ({j.L.p,j.L.h,w} : Finset α) then 1 else 0) :=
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
  have hp : i ∈ ({j.L.u,j.L.v,w} : Finset α) ↔ i ∈ j.L.P := by simp [hi,Wing.P]
  have hq : i ∈ ({j.L.p,j.L.h,w} : Finset α) ↔ i ∈ j.L.Q := by simp [hi,Wing.Q]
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


theorem joinedN (j : Gap H x y z) (w : α) :
    (verts (j.joined w)).card ≤ (verts (room H x y z)).card + 1 := by
  obtain ⟨hu,hv,hp,hh⟩ := j.old4
  have h : verts (j.joined w) ⊆ insert w (verts (room H x y z)) := by
    rw [joined,verts_insert,add_leaf_verts hu hv]
    exact Finset.union_subset
      (Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem hp,Finset.insert_subset_iff.mpr
        ⟨Finset.mem_insert_of_mem hh,Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩⟩)
      (Finset.Subset.refl _)
  exact (Finset.card_le_card h).trans (Finset.card_insert_le _ _)

theorem joinedM (j : Gap H x y z) (w : α) :
    (j.joined w).card ≤ (room H x y z).card + 2 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)

theorem joinedTau (j : Gap H x y z) (hw : w ∉ verts (room H x y z)) :
    tau (room H x y z) + 1 ≤ tau (j.joined w) :=
  join_tau j.allowed.inA.edges_nonempty hw
    (j.cross (by simp [Wing.P]) (by simp [Wing.Q]))
    (j.cross (by simp [Wing.P]) (by simp [Wing.Q]))
    (j.cross (by simp [Wing.P]) (by simp [Wing.Q]))
    (j.cross (by simp [Wing.P]) (by simp [Wing.Q]))

theorem adjacent [Infinite α] (j : Gap H x y z) (hl : Low α H.card (H.card+1)) :
    (adjGraph (room H x y z)).Adj j.L.p j.L.h := by
  by_contra hn
  obtain ⟨w,hw⟩ := Infinite.exists_notMem_finset (verts (room H x y z))
  have ha := j.joinedA hw hn
  have hc := j.cutFree hl hw
  have hw' : w ∈ verts (j.joined w) :=
    mem_verts_of_mem (Finset.mem_insert_self _ _) (by simp)
  have hA := Allowed.of_connected ha (j.joinedSub hw) ⟨w,hw',Nat.lt_succ_of_le (j.degW hw)⟩ hc.connected
  have hm := j.m_small
  have h1 := j.joinedN w
  have h2 := j.joinedM w
  have h3 := j.joinedTau hw
  have h4 := hc.ncomp_eq_one ha
  have h5 := (j.conn hl).ncomp_eq_one j.allowed.inA
  have h6 := j.bound hl
  have h0 := j.s.root.earlier (j.joined w) hA hc (by omega)
  unfold U at h0 h6
  omega

end Gap
end PA757.Cycles

