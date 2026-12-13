module

public import ColdCore

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Old occurrences and the two new links in a deletion of a marked degree-two point.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C : System α} {x y z : α} {b : α → ℕ}
  {P Q : Finset α} {M L : ℕ}

theorem single_lost_mem (he : P ∈ H \ del H {x}) : x ∈ P := by
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
  by_contra hx
  exact hn (Finset.mem_filter.mpr ⟨he,by simpa using hx⟩)

theorem degree_two_links (ha : InA H) (hx : x ∈ verts H) (dx : deg H x = 2)
    (hn : (isolates H {x}).card = 0) :
    ∃ P Q : Finset α, linkDemands H (del H {x}) = {P,Q} ∧
      P.card = 2 ∧ Q.card = 2 ∧ Disjoint P Q := by
  let F := del H {x}
  have hsize : (H \ F).card = 2 := (single_loss_eq H x).trans dx
  obtain ⟨e,f,hef,heq⟩ := Finset.card_eq_two.mp hsize
  have he : e ∈ H \ F := by rw [heq]; simp
  have hf : f ∈ H \ F := by rw [heq]; simp
  have h₂ : ∀ d ∈ H \ F, (d ∩ verts F).card = 2 := by
    intro d hd
    exact single_links_are_pairs ha hx hn (linkDemands_mem.mpr ⟨d,hd,rfl⟩)
  refine ⟨e ∩ verts F,f ∩ verts F,?_,h₂ _ he,h₂ _ hf,?_⟩
  · change (H \ F).image (fun d => d ∩ verts F) = _
    rw [heq]
    simp
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  obtain ⟨hye,hyF⟩ := Finset.mem_inter.mp hy
  have hxy : x ≠ y := fun h =>
    (Finset.disjoint_left.mp (disjoint_verts_del H {x}) hyF) (by simp [h])
  exact hef (eq_of_two_common ha.1 (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp hf).1
    hxy (single_lost_mem he) hye (single_lost_mem hf) (Finset.mem_inter.mp hy').1)

structure ColdDrop (H F : System α) (b : α → ℕ) (M L : ℕ) : Prop where
  core : ColdCore H b M L
  sub : F ⊂ H
  edges : F.card + 2 = H.card
  old : weight F b = 3
  many : 2 ≤ (anchors F b).card
  total : weight F (remark H F b) = 7
  pair : ∃ P Q, linkDemands H F = {P,Q} ∧ P.card = 2 ∧ Q.card = 2 ∧ Disjoint P Q
  excess : Excess F (remark H F b) ≤ 2 + 2 * (ncomp F : ℤ)
  small : Excess F (remark H F b) ≤ 10
  bad : ¬ CanMeet F (insert (anchors F b) (linkDemands H F))

theorem ColdCore.drop (h : ColdCore H b M L) (he : Earlier α M)
    (hx : x ∈ anchors H b) (dx : deg H x = 2) : ColdDrop H (del H {x}) b M L := by
  have hxH := (mem_anchors.mp hx).1
  have hb := h.one hx dx
  have hm := h.size
  have huv := h.excess
  obtain ⟨he0,he1,hk⟩ := he.bad_del h.allowed h.conn h.enough (by omega) hxH (h.bad x hx)
  have hn : (isolates H {x}).card = 0 := by omega
  have hf := del_strict hxH
  have hcount := card_eq_card_del_add_deg H x
  have hlost : verts H \ verts (del H {x}) = {x} := by
    have hX := Finset.singleton_subset_iff.mpr hxH
    have hh := removed_count hX
    exact (Finset.eq_of_subset_of_card_le (removed_subset hX) (by omega)).symm
  have hw := weight_partition hf.1 b
  rw [hlost, Finset.sum_singleton,h.count,hb] at hw
  have hw' := weight_remark_balance h.allowed.inA hf.1 b
  rw [hlost,Finset.sum_singleton,hb,dx,h.count,single_loss_eq,dx] at hw'
  have ha : (anchors H b).erase x ⊆ anchors (del H {x}) b := by
    intro w hw
    obtain ⟨hwx,hw⟩ := Finset.mem_erase.mp hw
    obtain ⟨hw,bw⟩ := mem_anchors.mp hw
    exact mem_anchors.mpr ⟨survives_delete hw hwx.symm hn,bw⟩
  have hc := Finset.card_le_card ha
  rw [Finset.card_erase_of_mem hx] at hc
  have hc' := h.many
  refine ⟨h,hf,by omega,by omega,by omega,by omega,
    degree_two_links h.allowed.inA hxH dx hn,by omega,by omega,?_⟩
  apply no_lift_unavailable (tau_del_of_forced h.allowed.inA.edges_nonempty
    (fun T hT hxT => h.bad x hx ⟨T,hT,hxT⟩))
  intro z hz
  obtain ⟨hz,bz⟩ := mem_anchors.mp hz
  exact h.bad z (mem_anchors.mpr ⟨verts_mono hf.1 hz,bz⟩)

theorem ColdDrop.allowed (d : ColdDrop H F b M L) : Allowed F := d.core.allowed.mono d.sub.1

theorem ColdDrop.enough (d : ColdDrop H F b M L) : Sufficient F (remark H F b) :=
  d.core.enough.remark d.sub.1

theorem ColdDrop.size (d : ColdDrop H F b M L) : F.card + 5 ≤ M := by
  have := d.core.size
  have := d.edges
  omega

theorem ColdDrop.order (d : ColdDrop H F b M L) : F.card + 5 ≤ L := by
  have := d.core.order
  have := d.edges
  omega

theorem ColdDrop.old_low (d : ColdDrop H F b M L) (hx : x ∈ anchors F b) : deg F x ≤ 2 :=
  (PA757.deg_mono d.sub.1 x).trans (d.core.low (mem_anchors.mpr
    ⟨verts_mono d.sub.1 (mem_anchors.mp hx).1,(mem_anchors.mp hx).2⟩))

theorem ColdDrop.degrees (d : ColdDrop H F b M L) (hx : x ∈ verts F) :
    deg F x + remark H F b x ≤ 3 := by
  have hd := d.core.degs x (verts_mono d.sub.1 hx)
  rw [remark_apply hx]
  have := deg_split d.sub.1 x
  omega

theorem marked_link_origin (hl : linkDemands H F = {P,Q})
    (hx : x ∈ anchors F (remark H F b)) : x ∈ anchors F b ∨ x ∈ P ∨ x ∈ Q := by
  obtain ⟨hx,hb⟩ := mem_anchors.mp hx
  rw [remark_apply hx] at hb
  by_cases hb' : 0 < b x
  · exact Or.inl (mem_anchors.mpr ⟨hx,hb'⟩)
  have hp : 0 < deg (H \ F) x := by omega
  obtain ⟨e,he,hxe⟩ := in_verts_iff.mp (deg_mem_iff.mp hp)
  have hmem : e ∩ verts F ∈ linkDemands H F := linkDemands_mem.mpr ⟨e,he,rfl⟩
  rw [hl] at hmem
  have hx' : x ∈ e ∩ verts F := Finset.mem_inter.mpr ⟨hxe,hx⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with h|h
  · exact Or.inr (Or.inl (h ▸ hx'))
  exact Or.inr (Or.inr (h ▸ hx'))

theorem ColdDrop.positive (d : ColdDrop H F b M L) : 1 ≤ ncomp F := by
  obtain ⟨x,hx,-⟩ := Finset.one_lt_card.mp d.many
  rw [ncomp_eq_card_comps]
  exact Finset.card_pos.mpr ⟨compOf F x,mem_comps.mpr ⟨x,anchors_vertices hx,rfl⟩⟩

theorem ColdDrop.meets_links (d : ColdDrop H F b M L) :
    comps F ⊆ (linkDemands H F).biUnion (meetingPieces F) :=
  connected_meeting_links d.core.conn d.sub

theorem ColdDrop.marked (_d : ColdDrop H F b M L) :
    UsesMarks F (remark H F b) (insert (anchors F b) (linkDemands H F)) :=
  link_extra_marks H anchors_vertices (fun _ hx => (mem_anchors.mp hx).2)

theorem ColdDrop.two (d : ColdDrop H F b M L) (he : Earlier α M) : ncomp F ≤ 2 := by
  by_contra! hk
  obtain ⟨P₀,Q₀,hl,hp₂,hq₂,-⟩ := d.pair
  have hlinks : (linkDemands H F).card ≤ 2 := by
    rw [hl]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hpair : ∀ P ∈ linkDemands H F, P.card = 2 := by
    rw [hl]
    simp [hp₂,hq₂]
  have hne : ∀ e ∈ insert (anchors F b) (linkDemands H F), e.Nonempty := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact Finset.card_pos.mp (by have := d.many; omega)
    exact Finset.card_pos.mp (by rw [hpair _ he]; decide)
  have hm := d.size
  obtain ⟨h2,C,hC,P,hp,hpC,hoC⟩ := component_hall_failure d.allowed.inA
    (he.components_available d.allowed d.enough (by omega) d.small) hlinks
    (by omega) d.meets_links d.marked.onVerts hne d.bad
  obtain ⟨Q,hq,-,hDQ⟩ := card_two_other h2 hp
  have ht := d.meets_links
  rw [hDQ] at ht
  obtain ⟨x,hx,hnx⟩ := link_outside_component hC hpC ht (by omega)
  have hxF := (link_positive hq hx).2
  let B := compOf F x
  have hB : B ∈ comps F := mem_comps.mpr ⟨x,hxF,rfl⟩
  have hBC : B ≠ C := fun h => hnx (h ▸ (show x ∈ verts B from mem_verts_compOf hxF))
  have hsub : anchors B (remark H F b) ⊆ Q := by
    intro v hv
    obtain ⟨hv,bv⟩ := mem_anchors.mp hv
    have hvF := verts_mono (isClosedIn_of_mem_comps hB).1 hv
    have hn := Finset.disjoint_left.mp (disjoint_verts_of_comps hB hC hBC) hv
    rcases marked_link_origin hDQ (mem_anchors.mpr ⟨hvF,bv⟩) with ho|hp'|hq'
    · exact (hn (hoC ho)).elim
    · exact (hn (hpC hp')).elim
    exact hq'
  have hqB : Q ⊆ verts B := by
    obtain ⟨y,hy,z,hz,hyz⟩ := component_two_anchors d.enough hB
    have hlt := Finset.one_lt_card.mpr ⟨y,hy,z,hz,hyz⟩
    rw [← Finset.eq_of_subset_of_card_le hsub (by rw [hpair Q hq]; exact hlt)]
    exact anchors_vertices
  have hfin : comps F ⊆ ({C,B} : Finset (System α)) := by
    refine Finset.Subset.trans ht ?_
    rw [Finset.biUnion_insert,Finset.singleton_biUnion]
    simpa using Finset.union_subset_union (meeting_single_component hC hpC)
      (meeting_single_component hB hqB)
  have hcard := Finset.card_le_card hfin
  rw [Finset.card_pair hBC.symm] at hcard
  rw [ncomp_eq_card_comps] at hk
  omega

end PA757
