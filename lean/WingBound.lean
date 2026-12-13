import ThirdPin
/- The two unavailable points must be singly marked leaves.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys} {x y z w u v a b c d p q r t : ℝ} {e f g T : link}
namespace Gap
variable (j : Gap H x y z)
include j

theorem tight_P (two : deg (room H x y z) j.L.p = 2)
    (hu : u ∈ j.L.P) (hv : v ∈ j.L.P) (ne : u ≠ v) :
    deg j.rest u + j.nextMarks v ≤ 2 := by
  let C := compOf j.rest u
  have prior := j.s.root.prior
  have light := j.s.root.light
  have m := j.rest_margin
  have price : cost j.rest j.nextMarks ≤ 431 := by have := j.rest_cap;omega
  have vu := j.bothP hu
  have vv := j.bothP hv
  have bu := j.mark_P hu vu
  have bv := j.mark_P hv vv
  have hc : C ∈ comps j.rest := mem_comps.mpr ⟨u,vu,rfl⟩
  have cu : u ∈ verts C := mem_verts_compOf vu
  have cv : v ∈ verts C := by
    have h' : compOf j.rest v ∈ comps j.rest := mem_comps.mpr ⟨v,vv,rfl⟩
    by_cases eq : C = compOf j.rest v
    · rw [eq];exact mem_verts_compOf vv
    have := prior.two_budget j.rest_allowed j.rest_suff (by omega) hc h' eq
    have := prior.bad_comp j.rest_allowed j.rest_suff (by omega) hc cu bu (j.unavailable hu)
    have := prior.bad_comp j.rest_allowed j.rest_suff (by omega) h' (mem_verts_compOf vv) bv (j.unavailable hv)
    omega
  have cl := isClosedIn_of_mem_comps hc
  have := Finset.card_le_card cl.1
  have bc : 0 < restrictMarks C j.nextMarks u := by rwa [restrictMarks_apply cu]
  have bd : 0 < restrictMarks C j.nextMarks v := by rwa [restrictMarks_apply cv]
  have au : ¬ Available C u := fun h => j.unavailable hu (closed_available_lift j.rest_allowed.inA cl h)
  have av : ¬ Available C v := fun h => j.unavailable hv (closed_available_lift j.rest_allowed.inA cl h)
  have w := j.three_units hc hu hv ne cu cv
  have w' : 3 ≤ weight C (restrictMarks C j.nextMarks) := by rwa [weight_restrictMarks]
  have high := (light.bad_connected prior (j.rest_allowed.component hc)
    (connected_component j.rest_allowed.inA hc) (j.rest_suff.component hc) (j.rest_low.piece hc)
    (by omega) (by omega) cu cv ne bc bd au av).2 w'
  rw [cost_restrict] at high
  obtain ⟨a,ha,da,dr,bs⟩ := j.third
  have ca : a ∈ verts C := by
    have hd : compOf j.rest a ∈ comps j.rest := mem_comps.mpr ⟨a,ha,rfl⟩
    by_cases eq : C = compOf j.rest a
    · rw [eq];exact mem_verts_compOf ha
    have := Finset.card_le_card (isClosedIn_of_mem_comps hd).1
    have lo := light.leaf prior (j.rest_allowed.component hd) (j.rest_suff.component hd)
      (by omega) (by omega) ((component_deg hd (mem_verts_compOf ha)).trans dr)
    rw [cost_restrict] at lo
    have := prior.two_budget j.rest_allowed j.rest_suff (by omega) hc hd eq
    omega
  have upper := prior.budget j.rest_allowed j.rest_suff (by omega) hc
  have goal := spare_leaf light prior (j.rest_allowed.component hc) (connected_component j.rest_allowed.inA hc)
    (j.rest_suff.component hc) (j.rest_low.piece hc) (by omega) cu cv ne bc bd au av
    ca (by rwa [restrictMarks_apply ca]) ((component_deg hc ca).trans dr)
    (unequal_deg (j.L.cubicP hu) da).symm (unequal_deg (j.L.cubicP hv) da).symm
    (by rw [component_deg hc cu,restrictMarks_apply cu,j.balance hu]
        exact Nat.add_le_add_right (j.degreeUpper (Finset.mem_union_left _ hu)) _)
    w' (by rw [cost_restrict];omega)
  rwa [component_deg hc cu,restrictMarks_apply cv] at goal

theorem one_room (two : deg (room H x y z) j.L.p = 2)
    (ht : t ∈ j.L.P) : deg (room H x y z) t = 1 := by
  have he := (triple_ne j.s.L j.L.far).2.2
  obtain ⟨w,hw,ne⟩ : ∃ w ∈ j.L.P, t ≠ w := by
    rcases Finset.mem_insert.mp ht with h|h
    · exact ⟨j.L.v,by simp [Wing.P],h ▸ he⟩
    exact ⟨j.L.u,by simp [Wing.P],by rw [Finset.mem_singleton.mp h];exact he.symm⟩
  have := j.tight_P two ht hw ne
  have := j.tight_P two hw ht ne.symm
  have := one_le_deg (j.bothP ht)
  have := one_le_deg (j.bothP hw)
  have := j.mark_P ht (j.bothP ht)
  have := j.mark_P hw (j.bothP hw)
  have := j.balance ht
  omega
end Gap
#print axioms Gap.one_room
end PA757.Review.Psi.Rings

