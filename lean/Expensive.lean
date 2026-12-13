module

public import LinkLift

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
The cost of two unavailable low anchors.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C D : System α} {x y z : α} {b : α → ℕ}
  {O P Q : Finset α} {M L : ℕ}

theorem survives_delete (hy : y ∈ verts H) (hne : x ≠ y)
    (hn : (isolates H {x}).card = 0) : y ∈ verts (del H {x}) := by
  by_contra hf
  have hi : y ∈ isolates H {x} := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hy,hf⟩,by simp [hne.symm]⟩
  rw [Finset.card_eq_zero.mp hn] at hi
  contradiction

theorem single_plus_pairs (y : α) (h : ∀ P ∈ D, P.card = 2) :
    PairList (insert {y} D) where
  ne e he := by
    rcases Finset.mem_insert.mp he with rfl|he
    · exact Finset.singleton_nonempty _
    exact Finset.card_pos.mp (by rw [h e he]; decide)
  unique e he f hf he1 hf1 := by
    have heq : e = {y} := (Finset.mem_insert.mp he).resolve_right
      (fun hh => by have := h e hh; omega)
    have hfq : f = {y} := (Finset.mem_insert.mp hf).resolve_right
      (fun hh => by have := h f hh; omega)
    exact heq.trans hfq.symm

theorem meet_pair_other (ha : InA F) (hc : C ∈ comps F)
    (hm : CanMeet C {O,P}) (hy : Available (F \ C) y) (hq : y ∈ Q) :
    CanMeet F (insert O {P,Q}) := by
  obtain ⟨S,hS,hs⟩ := hm
  obtain ⟨T,hT,ht⟩ := hy
  refine ⟨S ∪ T,closed_tau_combine ha (isClosedIn_of_mem_comps hc) hS hT,?_⟩
  intro e he
  rcases show e ∈ ({O,P} : System α) ∨ e = Q by simpa [or_assoc] using he with he'|rfl
  · obtain ⟨w,hw⟩ := hs e he'
    exact ⟨w,Finset.inter_subset_inter (Finset.Subset.refl _) Finset.subset_union_left hw⟩
  exact ⟨y,Finset.mem_inter.mpr ⟨hq,Finset.mem_union_right _ ht⟩⟩

theorem Low.expensive_connected [Infinite α] (hl : Low α M L)
    (he : Earlier α M) (ha : Allowed H) (hc : Connected H) (hb : Sufficient H b)
    (hm : H.card + 3 ≤ M) (hn : H.card + 2 ≤ L)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (hne : x ≠ y)
    (bx : 0 < b x) (by' : 0 < b y) (dx : deg H x ≤ 2) (dy : deg H y ≤ 2)
    (ux : ¬Available H x) (uy : ¬Available H y) : 19 ≤ Excess H b := by
  by_contra! hu
  let F := del H {x}
  let D := linkDemands H F
  let b' := remark H F b
  have hf : F ⊂ H := del_strict hx
  have haF := ha.mono hf.1
  have hbF : Sufficient F b' := hb.remark hf.1
  have hsize := Finset.card_lt_card hf
  have hcount := one_le_deg hx
  obtain ⟨he0,he1,hk⟩ := he.bad_del ha hc hb (by omega) hx ux
  have hs : (isolates H {x}).card = 0 := by omega
  have hsmall : Excess F b' ≤ 10 := by unfold b' F; omega
  have hyF : y ∈ verts F := survives_delete hy hne hs
  have hb'y : 0 < b' y := surviving_mark hyF by'
  have dyF : deg F y ≤ 2 := (PA757.deg_mono hf.1 y).trans dy
  have hD : D.card ≤ deg H x := link_count_le H x
  have hP : ∀ P ∈ D, P.card = 2 := fun _ hp => single_links_are_pairs ha.inA hx hs hp
  have hpair := single_plus_pairs y hP
  have hmark : UsesMarks F b' (insert {y} D) :=
    link_extra_marks H (Finset.singleton_subset_iff.mpr hyF) (by simpa using by')
  have ht : comps F ⊆ D.biUnion (meetingPieces F) := connected_meeting_links hc hf
  have hbad : ¬CanMeet F (insert {y} D) :=
    no_lift_unavailable (tau_del_of_forced ha.inA.edges_nonempty
      (fun T hT hxT => ux ⟨T,hT,hxT⟩)) (by simpa using uy)
  have hk1 : 1 ≤ ncomp F := by
    rw [ncomp_eq_card_comps]
    exact Finset.card_pos.mpr ⟨compOf F y,mem_comps.mpr ⟨y,hyF,rfl⟩⟩
  change Excess F b' ≤ Excess H b - 10 - 5 * (deg H x : ℤ) +
        2 * (ncomp F : ℤ) - b x - 9 * ((isolates H {x}).card : ℤ) at he1
  change 0 ≤ Excess F b' at he0
  have hmeet : ∀ C ∈ comps F, ∀ P ∈ D, P ⊆ verts C → y ∈ verts C →
      Excess F b' ≤ 4 → CanMeet C {{y},P} := by
    intro C hC P hP' hPC hyC hex
    exact hl.prescribe_in_link_component he ha hf.1 hbF (by omega) (by omega)
      hex hC hyC hb'y dyF hP' (hP P hP') hPC (fun _ hp => link_marked b hP' hp)
  by_cases hk' : ncomp F = 1
  · have hF : F ∈ comps F := by
      rw [comps_eq_singleton (connected_of_ncomp haF.inA hk') haF.inA]
      simp
    obtain ⟨P,hp,_⟩ := Finset.mem_biUnion.mp (ht hF)
    have hpF : P ⊆ verts F := fun _ h => (link_positive hp h).2
    have hD' : D = {P} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hp) (by rw [Finset.card_singleton]; omega)).symm
    apply hbad
    rw [hD']
    exact hmeet F hF P hp hpF hyF (by omega)
  by_cases hk'' : ncomp F ≤ D.card
  · exact hbad (hl.canMeet_single_pairs he haF hbF (by omega) (by omega)
      (by omega) hmark hpair)
  obtain ⟨h2,C,hC,P,hp,hpC,hyC⟩ := component_hall_failure haF.inA
    (he.components_available haF hbF (by omega) hsmall) (hD.trans dx)
    (by omega) ht hmark.onVerts hpair.ne hbad
  obtain ⟨Q,hq,-,hDQ⟩ := card_two_other h2 hp
  rw [hDQ] at ht hbad
  have hq2 := hP Q hq
  have h3 := link_component_count hC hpC ht
  obtain ⟨w,hw,hnw⟩ := link_outside_component hC hpC ht (by omega)
  have hav := he.component_available_elsewhere haF hbF (by omega) hsmall hC
    (link_positive hq hw).2 hnw
  exact hbad (meet_pair_other haF.inA hC
    (hmeet C hC P hp hpC (Finset.singleton_subset_iff.mp hyC) (by omega)) hav hw)

theorem Earlier.bad_component_cost (he : Earlier α M) (ha : Allowed H)
    (hb : Sufficient H b) (hm : H.card ≤ M) (hc : C ∈ comps H)
    (hx : x ∈ verts C) (bx : 0 < b x) (ux : ¬ Available H x) : 12 ≤ Excess C b := by
  have hcl := isClosedIn_of_mem_comps hc
  have h := he.bad_excess (ha.component hc) (connected_component ha.inA hc)
    (hb.component hc) ((Finset.card_le_card hcl.1).trans hm) hx
    (fun hv => ux (closed_available_lift ha.inA hcl hv))
  rw [excess_restrict,restrictMarks_apply hx] at h
  have := one_le_deg hx
  omega

theorem Low.expensive [Infinite α] (hl : Low α M L)
    (he : Earlier α M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card + 3 ≤ M) (hn : H.card + 2 ≤ L)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (hne : x ≠ y)
    (bx : 0 < b x) (by' : 0 < b y) (dx : deg H x ≤ 2) (dy : deg H y ≤ 2)
    (ux : ¬Available H x) (uy : ¬Available H y) : 19 ≤ Excess H b := by
  have hC : compOf H x ∈ comps H := mem_comps.mpr ⟨x,hx,rfl⟩
  have hD : compOf H y ∈ comps H := mem_comps.mpr ⟨y,hy,rfl⟩
  have hxC := mem_verts_compOf hx
  have hyD := mem_verts_compOf hy
  by_cases h : compOf H x = compOf H y
  · rw [← h] at hyD
    have hcl := isClosedIn_of_mem_comps hC
    have hsize := Finset.card_le_card hcl.1
    have hcost := hl.expensive_connected he (ha.component hC)
      (connected_component ha.inA hC) (hb.component hC) (by omega) (by omega)
      hxC hyD hne (by rw [restrictMarks_apply hxC]; exact bx)
      (by rw [restrictMarks_apply hyD]; exact by')
      (by rw [component_deg hC hxC]; exact dx) (by rw [component_deg hC hyD]; exact dy)
      (fun h => ux (closed_available_lift ha.inA hcl h))
      (fun h => uy (closed_available_lift ha.inA hcl h))
    rw [excess_restrict] at hcost
    exact hcost.trans (he.component_budget ha hb (by omega) hC)
  have h1 := he.bad_component_cost ha hb (by omega) hC hxC bx ux
  have h2 := he.bad_component_cost ha hb (by omega) hD hyD by' uy
  have h3 := he.components_budget ha hb (by omega) hC hD h
  omega

end PA757
