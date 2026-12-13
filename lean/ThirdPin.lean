import SpareLeaf
/- Spare contact and mark balance at a wing.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys} {x y z w u v a b c d p q r t : ℝ} {e f g T : link}
namespace Gap
variable (j : Gap H x y z)
include j

theorem third : ∃ a ∈ verts j.rest, deg H a = 2 ∧ deg j.rest a = 1 ∧ 0 < j.nextMarks a := by
  obtain ⟨a,he,da⟩ := j.ph
  have h := (triple_ne j.allowed.inA.1 he)
  have va : a ∈ verts j.rest := j.keep (mem_verts_of_mem he (by simp))
    (by simp [Wing.Q,h.2.1.symm,h.2.2.symm])
  have ea : a ∈ verts (room H x y z \ j.rest) := mem_verts_of_mem
    (Finset.mem_sdiff.mpr ⟨he,by intro h;exact Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp h).2 (by simp)⟩) (by simp)
  have := one_le_deg ea
  refine ⟨a,va,da,?_,by rw [nextMarks,remark_apply va];omega⟩
  have := deg_mono (rmSub H x y z) a
  have := one_le_deg va
  have add : deg (room H x y z) a = deg j.rest a + deg (room H x y z \ j.rest) a :=
    deg_split (del_subset _ _) a
  omega

theorem balance (ht : t ∈ j.L.P) :
    deg j.rest t + j.nextMarks t = deg (room H x y z) t + 1 := by
  rw [nextMarks,remark_apply (j.bothP ht),Wing.marks,
    ite_eq_left (show t ∈ j.L.anchors from Finset.mem_union_left _ ht)]
  have add : deg (room H x y z) t = deg j.rest t + deg (room H x y z \ j.rest) t :=
    deg_split (del_subset _ _) t
  omega

theorem three_units {C : sys} (hc : C ∈ comps j.rest) (hu : u ∈ j.L.P)
    (hv : v ∈ j.L.P) (ne : u ≠ v) (cu : u ∈ verts C) (cv : v ∈ verts C) :
    3 ≤ weight C j.nextMarks := by
  have full := connected_meeting_links j.conn (del_strict j.old4.2.2.1)
  obtain ⟨e,he,hit⟩ := touch_iff.mp (full hc)
  obtain ⟨a,ea,ca⟩ := met_point hit
  have d : 0 < deg (room H x y z \ j.rest) a := (link_positive he ea).1
  have sub : ({u,v}:link) ⊆ verts C := Finset.insert_subset_iff.mpr
    ⟨cu,Finset.singleton_subset_iff.mpr cv⟩
  have u2 := Finset.sum_le_sum_of_subset (f:=j.L.marks) sub
  rw [Finset.sum_pair ne] at u2
  have := j.L.marked.mpr (show u ∈ j.L.anchors from Finset.mem_union_left _ hu)
  have := j.L.marked.mpr (show v ∈ j.L.anchors from Finset.mem_union_left _ hv)
  have := Finset.single_le_sum (f:=deg (room H x y z \ j.rest)) (fun _ _ => Nat.zero_le _) ca
  unfold weight
  rw [Finset.sum_congr rfl (g:=fun w => j.L.marks w + deg (room H x y z \ j.rest) w)
    (fun _ h => remark_apply (verts_mono (isClosedIn_of_mem_comps hc).1 h))]
  rw [Finset.sum_add_distrib]
  omega

end Gap
#print axioms Gap.three_units
end PA757.Review.Psi.Rings

