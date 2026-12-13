module

public import ColdCore

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Exit from the first deletion step of the no-leaf argument.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F : System α} {x y z w : α} {b : α → ℕ}
  {e f g : Finset α} {M L : ℕ}

structure CornerCut (H F : System α) (e f g : Finset α) : Prop where
  sub : F ⊂ H
  lost : H \ F = {e,f,g}
  incidentL : (e ∩ f).Nonempty
  incidentR : (e ∩ g).Nonempty
  distinct : e ≠ f ∧ e ≠ g ∧ f ≠ g
  gone : e ⊆ verts H \ verts F
  degrees : ∑ x ∈ e, deg H x = 5
  drop : tau H = tau F + 2

theorem LowPartial.cut_of_leaf (hp : LowPartial H M) (ha : InA H)
    (hu : U H ≤ 0) (dx : deg H x = 1) :
    ∃ F e f g, CornerCut H F e f g := by
  have hx : x ∈ verts H := deg_mem_iff.mp (by omega)
  obtain ⟨e,he,hxe⟩ := in_verts_iff.mp hx
  obtain ⟨y,z,hxy,hxz,hyz,heq⟩ := exists_eq_triple (ha.1.card3 _ he) hxe
  have hye : y ∈ e := by rw [heq]; simp
  have hze : z ∈ e := by rw [heq]; simp
  have dy := hp.corner (by omega) he hxe hye hxy dx
  have dz := hp.corner (by omega) he hxe hze hxz dx
  obtain ⟨f,hf,hyf,hfe⟩ := exists_other_edge dy he hye
  obtain ⟨g,hg,hzg,hge⟩ := exists_other_edge dz he hze
  have hfg : f ≠ g := by
    intro h
    exact hfe (eq_of_two_common ha.1 hf he hyz hyf (h.symm ▸ hzg) hye hze)
  let F := del H {y,z}
  have hY : ({y,z} : Finset α) ⊆ verts H := by
    rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨mem_verts_of_mem he hye,mem_verts_of_mem he hze⟩
  have hF : F ⊂ H := del_ssubset hY (Finset.insert_nonempty _ _)
  have ht : CanPrescribe H {y,z} := prescribe_pair_iff.mpr
    (hp.nonleafPair (by omega) (by omega) (by omega))
  have hdrop := (canPrescribe_iff ha).mp ht
  rw [Finset.card_pair hyz] at hdrop
  refine ⟨F,e,f,g,hF,?_,⟨y,Finset.mem_inter.mpr ⟨hye,hyf⟩⟩,
    ⟨z,Finset.mem_inter.mpr ⟨hze,hzg⟩⟩,⟨hfe.symm,hge.symm,hfg⟩,?_,?_,hdrop⟩
  · have hsub : ({e,f,g} : System α) ⊆ H \ F := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl
      · exact Finset.mem_sdiff.mpr ⟨he,fun h =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hye (by simp)⟩
      · exact Finset.mem_sdiff.mpr ⟨hf,fun h =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hyf (by simp)⟩
      · exact Finset.mem_sdiff.mpr ⟨hg,fun h =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hzg (by simp)⟩
    have hc := pair_loss_eq H y z
    have hi : 0 < ((H.filter (y ∈ ·)) ∩ H.filter (z ∈ ·)).card :=
      Finset.card_pos.mpr ⟨e,Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨he,hye⟩, Finset.mem_filter.mpr ⟨he,hze⟩⟩⟩
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hfe,Ne.symm hge]),Finset.card_pair hfg]
    unfold F
    omega
  · have hxi : x ∈ isolates H {y,z} := by
      apply isolated_of_meets hx (by simp [hxy,hxz])
      intro d hd hxd
      rw [leaf_only dx he hxe hd hxd]
      exact ⟨y, Finset.mem_inter.mpr ⟨hye,by simp⟩⟩
    rw [heq]
    exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hxi).1,removed_subset hY⟩
  · rw [heq,Finset.sum_insert (by simp [hxy,hxz]),Finset.sum_pair hyz,dx,dy,dz]
    decide

theorem CornerCut.lost_size (h : CornerCut H F e f g) :
    (H \ F).card = 3 := by
  obtain ⟨hef,heg,hfg⟩ := h.distinct
  rw [h.lost, Finset.card_insert_of_notMem (by simp [hef,heg]),Finset.card_pair hfg]

theorem CornerCut.edges (h : CornerCut H F e f g) : e ∈ H ∧ f ∈ H ∧ g ∈ H := by
  have hs : ({e,f,g} : System α) ⊆ H := h.lost ▸ (Finset.sdiff_subset : H \ F ⊆ H)
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using hs

theorem CornerCut.bad (h : CornerCut H F e f g) :
    ∀ x ∈ anchors F (remark H F 0), ¬ Available F x := by
  intro x hx
  obtain ⟨hx,hb⟩ := mem_anchors.mp hx
  rw [remark_apply hx,Pi.zero_apply,Nat.zero_add] at hb
  obtain ⟨d,hd,hdx⟩ := in_verts_iff.mp (deg_mem_iff.mp hb)
  rw [h.lost] at hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl
  · exact ((Finset.mem_sdiff.mp (h.gone hdx)).2 hx).elim
  · obtain ⟨z,hz⟩ := h.incidentR
    obtain ⟨hz,hzg⟩ := Finset.mem_inter.mp hz
    exact no_extend_one h.drop h.lost hz hzg hdx
  obtain ⟨z,hz⟩ := h.incidentL
  obtain ⟨hz,hzf⟩ := Finset.mem_inter.mp hz
  have hl := h.lost
  rw [Finset.pair_comm] at hl
  exact no_extend_one h.drop hl hz hzf hdx

theorem CornerCut.contacts (h : CornerCut H F e f g) (ha : InA H) :
    3 ≤ (anchors F (remark H F 0)).card + ((verts H \ verts F) \ e).card := by
  obtain ⟨he,hf,hg⟩ := h.edges
  obtain ⟨hef,heg,hfg⟩ := h.distinct
  refine (three_arm_contacts ha he hf hg hef.symm heg.symm hfg).trans
    ((Finset.card_le_card ?_).trans (Finset.card_union_le _ _))
  intro w hw
  obtain ⟨hw,hwe⟩ := Finset.mem_sdiff.mp hw
  have hv : w ∈ verts (H \ F) := by
    rw [h.lost]
    rcases Finset.mem_union.mp hw with hw|hw
    · exact mem_verts_of_mem (show f ∈ ({e,f,g} : System α) by simp) hw
    exact mem_verts_of_mem (show g ∈ ({e,f,g} : System α) by simp) hw
  by_cases hwF : w ∈ verts F
  · exact Finset.mem_union_left _ (mem_anchors.mpr
      ⟨hwF,by rw [remark_apply hwF,Pi.zero_apply,Nat.zero_add]; exact one_le_deg hv⟩)
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨verts_mono Finset.sdiff_subset hv,hwF⟩,hwe⟩)

theorem CornerCut.weight (h : CornerCut H F e f g) (ha : InA H) :
    weight F (remark H F 0) + (∑ x ∈ (verts H \ verts F) \ e, deg H x) = 4 := by
  have hs := Finset.sum_sdiff (f := deg H) h.gone
  rw [h.degrees] at hs
  have hw := weight_remark_balance ha h.sub.1 0
  rw [h.lost_size,show PA757.weight H 0 = 0 by simp [PA757.weight]] at hw
  simp only [Pi.zero_apply, Nat.zero_add] at hw
  omega

theorem CornerCut.potential (h : CornerCut H F e f g) (ha : InA H)
    (hc : CutFree H) (hu : U H ≤ 0) :
    Excess F (remark H F 0) ≤ 21 + 2 * (ncomp F : ℤ) -
      9 * (((verts H \ verts F) \ e).card : ℤ) := by
  have hs : ((verts H \ verts F) \ e).card ≤
      ∑ x ∈ (verts H \ verts F) \ e, deg H x := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun _ hx =>
      one_le_deg (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1)
  have hv := Finset.card_sdiff_add_card_eq_card h.gone
  rw [ha.1.card3 _ h.edges.1] at hv
  have hv' := Finset.card_sdiff_add_card_eq_card (verts_mono h.sub.1)
  have hm := Finset.card_sdiff_add_card_eq_card h.sub.1
  rw [h.lost_size] at hm
  have hw := h.weight ha
  have ht := h.drop
  rw [Excess_eq]
  unfold U at hu ⊢
  rw [hc.ncomp_eq_one ha] at hu
  omega

theorem CornerCut.cold [Infinite α] (h : CornerCut H F e f g) (hl : Low α M L)
    (he : Earlier α M) (ha : Allowed H) (hc : CutFree H) (hu : U H ≤ 0)
    (hL : H.card = L) (hm : L ≤ M) : ColdCore F (remark H F 0) M L := by
  have hF := ha.mono h.sub.1
  have hb := hc.remark h.sub
  have hs := Finset.card_sdiff_add_card_eq_card h.sub.1
  rw [h.lost_size] at hs
  have hd : ∀ x ∈ verts F, deg F x + remark H F 0 x ≤ 3 := by
    intro x hx
    rw [remark_apply hx, Pi.zero_apply, Nat.zero_add, ← deg_split h.sub.1]
    exact ha.subcubic x
  have hu' := h.potential ha.inA hc hu
  have hcost := hl.cost_all_bad he hF hb (by omega) (by omega) hd h.bad
  have hcontacts := h.contacts ha.inA
  have hk : ncomp F = 1 := by
    by_contra hn
    obtain ⟨x,hx⟩ := Finset.card_pos.mp
      (show 0 < (anchors F (remark H F 0)).card by omega)
    have hpos : 1 ≤ ncomp F := by
      rw [ncomp_eq_card_comps]
      exact Finset.card_pos.mpr ⟨compOf F x,mem_comps.mpr ⟨x,anchors_vertices hx,rfl⟩⟩
    omega
  have hzero := Finset.card_eq_zero.mp (show ((verts H \ verts F) \ e).card = 0 by omega)
  have hw := h.weight ha.inA
  rw [hzero,Finset.sum_empty] at hw
  exact ⟨hF,connected_of_ncomp hF.inA hk,hb,by omega,by omega,by omega,
    by omega,by omega,hd,h.bad⟩

end PA757
