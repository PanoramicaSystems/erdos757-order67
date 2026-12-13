import WingForce
/- The last deletion gives cost at most 21.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys} {x y z w u v a b c d p q r t : ℝ} {e f g T : link}
namespace Gap
variable (j : Gap H x y z)

noncomputable abbrev last := del j.rest {j.R.p}
noncomputable abbrev remMarks := remark j.rest j.last j.nextMarks

include j

theorem last_sub : j.last ⊆ room H x y z := (del_subset _ _).trans (del_subset _ _)

theorem last_margin : j.last.card + 8 ≤ j.s.M :=
  le_trans (Nat.add_le_add_right (Finset.card_le_card (del_subset _ _)) _) j.rest_margin

theorem last_suff : Sufficient j.last j.remMarks := j.rest_suff.remark (del_subset _ _)

theorem last_cost : cost j.last j.remMarks ≤ 21 ∧ (isolates j.rest {j.R.p}).card = 1 := by
  have := j.last_margin
  have := j.s.root.prior.nonneg (j.allowed.mono j.last_sub) j.last_suff (by omega)
  have pay := cost_bad j.rest_allowed.inA (j.bothP j.in_left) (j.unavailable j.in_left) j.nextMarks
  have := j.mark_P j.in_left (j.bothP j.in_left)
  have := one_le_deg (j.bothP j.in_left)
  have := Finset.card_pos.mpr (show (isolates j.rest {j.R.p}).Nonempty from ⟨_,j.k_isolated⟩)
  have := j.rest_cap
  have := j.forced
  dsimp only at pay
  unfold remMarks last at *
  omega

theorem last_n : (verts j.last).Nonempty := by
  have eq := card_verts_eq_del (Finset.singleton_subset_iff.mpr (j.bothP j.in_left))
  rw [Finset.card_singleton,j.last_cost.2] at eq
  have h := card_verts_eq_del (Finset.singleton_subset_iff.mpr j.old4.2.2.1)
  rw [Finset.card_singleton,show isolates (room H x y z) {j.L.p} = _ from j.isolate,Finset.card_singleton] at h
  have := j.n_eq
  have := j.s.root.large
  apply Finset.card_pos.mp
  unfold last rest at *
  omega

theorem last_boundary : MarkedIn (del H {z}) j.last j.remMarks := by
  have r : MarkedIn (del H {z}) (room H x y z) j.L.marks := by
    intro t ht
    obtain ⟨vt,ve⟩ := Finset.mem_inter.mp ht
    obtain ⟨e,he,te⟩ := in_verts_iff.mp ve
    obtain ⟨he,no⟩ := Finset.mem_sdiff.mp he
    obtain ⟨a,b,c,d⟩ := j.outsideRoom vt
    exact j.L.marked.mpr ((j.border_room he no te).resolve_left (by simp [a,b,c,d]))
  exact (r.down (del_subset _ {j.L.p})).down (del_subset _ _)

theorem lacks (ht : t ∈ verts j.last) :
    t ≠ z ∧ t ≠ y ∧ t ≠ j.R.a ∧ t ≠ j.R.h ∧ t ≠ j.R.p ∧ t ≠ j.L.p := by
  have h := j.outsideRoom (verts_mono j.last_sub ht)
  have k : j.R.h ∉ verts j.last := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp j.k_isolated).1).2
  obtain ⟨e,he,te⟩ := in_verts_iff.mp ht
  exact ⟨fun eq => no_mem_del (roomSub _ _ _ _ (j.last_sub he)) (eq ▸ te),
    h.2.1,h.2.2.2,fun eq => k (eq ▸ ht),fun eq => no_mem_del he (eq ▸ te),
    fun eq => no_mem_del (del_subset _ _ he) (eq ▸ te)⟩

theorem contact {C : sys} (sub : C ⊆ j.last) :
    (border H C).card ≤ (border (del H {z}) C).card + 1 := by
  have one : (j.R.P.erase j.L.p).card = 1 := by
    rw [Finset.card_erase_of_mem j.in_right,Wing.P,Finset.card_pair (triple_ne j.s.L j.R.far).2.2]
  rw [← one]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro t ht
  obtain ⟨vt,ve⟩ := Finset.mem_inter.mp ht
  obtain ⟨e,he,te⟩ := in_verts_iff.mp ve
  obtain ⟨he,no⟩ := Finset.mem_sdiff.mp he
  by_cases ze : z ∈ e
  · obtain ⟨nz,ny,na,nh,nq,np⟩ := j.lacks (verts_mono sub vt)
    apply Finset.mem_union_right
    refine Finset.mem_erase.mpr ⟨np,?_⟩
    rcases j.R.classify j.s he ze with eq|eq|eq <;> rw [eq] at te
    · simp [nz,na,nh] at te
    · simp [nz,ny,nq] at te
    exact (Finset.mem_insert.mp te).resolve_left nz
  exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨vt,mem_verts_of_mem
    (Finset.mem_sdiff.mpr ⟨mem_del_of_not_mem he ze,no⟩) te⟩)
end Gap
#print axioms Gap.contact
end PA757.Review.Psi.Rings

