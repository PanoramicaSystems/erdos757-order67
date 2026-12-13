import WingBound
/- Lost incidences and the opposite leaf. Adapts CycleForced and CycleEnd.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys} {x y z w u v a b c d p q r t : ℝ} {e f g T : link}
namespace Gap
variable (j : Gap H x y z)
include j

theorem core_right (ht : t ∈ j.L.anchors) (dt : deg H t = 3)
    (one : deg (room H x y z) t = 1) : t = j.R.p ∨ t ∈ j.R.P := by
  have h := j.anchorDegree ht
  have hx := j.beyond ht
  have ha : (adjGraph H).Adj z t := by
    by_contra hn
    rw [nonneighbor_loss hx hn,dt,one] at h
    omega
  obtain ⟨-,e,he,hze,hte⟩ := adj_iff_incident.mp ha
  rcases j.R.classify j.s he hze with h'|h'|h' <;> rw [h'] at hte
  · exact (j.R.outside.not_mem dt hx hte).elim
  · exact .inl (by simpa [hx.symm,(j.L.awayY j.s ht).symm] using hte)
  · exact .inr ((Finset.mem_insert.mp hte).resolve_left hx.symm)

theorem k_isolated : j.R.h ∈ isolates j.rest {j.R.p} := by
  obtain ⟨a,ha,da⟩ := j.rev.ph
  change {j.R.p,j.R.h,a} ∈ room H z y x at ha
  rw [room_symm] at ha
  have he : {j.R.p,j.R.h,a} ∈ j.rest :=
    mem_del_of_not_mem ha (by simp [j.pq,unequal_deg j.L.dp j.R.outside.db,unequal_deg j.L.dp da])
  have dh : deg (room H x y z) j.R.h = 1 := by
    rw [room_symm]
    exact j.rev.leafH
  have dh' : deg j.rest j.R.h = 1 := le_antisymm
    ((deg_mono (del_subset _ _) _).trans dh.le) (one_le_deg (mem_verts_of_mem he (by simp)))
  exact leaf_isolated dh' he (by simp) (by simp) (unequal_deg j.R.dp j.R.outside.db).symm

theorem forced : deg (room H x y z) j.L.p = 1 := by
  rcases j.p_cases with h|h
  · exact h
  have hq : j.R.p ∈ j.L.P := by
    by_contra no
    have both : ∀ t ∈ j.L.P, t ∈ ({z,j.R.u,j.R.v}:link) := by
      intro t ht
      have h' := j.core_right (Finset.mem_union_left _ ht) (j.L.cubicP ht) (j.one_room h ht)
      exact Finset.mem_insert_of_mem (h'.resolve_left (fun eq => no (eq ▸ ht)))
    have eq := eq_of_two_common j.s.L j.L.far j.R.far
      (triple_ne j.s.L j.L.far).2.2 (by simp) (by simp)
      (both j.L.u (by simp [Wing.P])) (both j.L.v (by simp [Wing.P]))
    have hz : z ∈ ({x,j.L.u,j.L.v}:link) := by rw [eq];simp
    exact j.far (inc j.L.far (by simp) hz j.ne)
  have := j.rest_margin
  have := avail_cost j.s.root.prior j.rest_allowed j.rest_suff (by omega)
    (j.bothP hq) (j.unavailable hq)
  have := j.mark_P hq (j.bothP hq)
  have := one_le_deg (j.bothP hq)
  have := Finset.card_pos.mpr (show (isolates j.rest {j.R.p}).Nonempty from ⟨_,j.k_isolated⟩)
  have := j.rest_cap
  omega

theorem in_right : j.L.p ∈ j.R.P :=
  (j.core_right j.marks4.2.2.1 j.L.dp j.forced).resolve_left j.pq

theorem in_left : j.R.p ∈ j.L.P := j.rev.in_right

theorem q_leaf : deg (room H x y z) j.R.p = 1 := by
  rw [room_symm]
  exact j.rev.forced
end Gap
#print axioms Gap.forced
end PA757.Review.Psi.Rings

