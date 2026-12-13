module

public import AnchorSums
public import HallReserve

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.

An additional demand is any nonempty finite set of vertices. The demands
need not be edges of the system and need not be disjoint. Each point
consumes as many anchor occurrences as demands containing that point.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C D W : System α} {b : α → ℕ}
  {e : Finset α}

/-- A minimum transversal can meet all demands at once. -/
def CanMeet (H D : System α) : Prop :=
  ∃ T, IsTauSet H T ∧ IsTransversal D T

/-- Multiplicities needed to use each listed incidence once. -/
structure UsesMarks (H : System α) (b : α → ℕ) (D : System α) : Prop where
  onVerts : verts D ⊆ verts H
  count : ∀ x ∈ verts H, deg D x ≤ b x

/-- The possible pieces to which a demand can be assigned. -/
noncomputable def meetingPieces (F : System α) (e : Finset α) : Finset (System α) :=
  (comps F).filter fun C => (e ∩ verts C).Nonempty

theorem mem_meetingPieces : C ∈ meetingPieces F e ↔ C ∈ comps F ∧ (e ∩ verts C).Nonempty :=
  Finset.mem_filter

theorem meetingPieces_subset (F : System α) (e : Finset α) : meetingPieces F e ⊆ comps F :=
  Finset.filter_subset _ _

theorem meetingPieces_nonempty (he : e.Nonempty) (hv : e ⊆ verts F) :
    (meetingPieces F e).Nonempty := by
  obtain ⟨x,hx⟩ := he
  exact ⟨compOf F x, mem_meetingPieces.mpr ⟨mem_comps.mpr ⟨x,hv hx,rfl⟩,
    ⟨x,Finset.mem_inter.mpr ⟨hx,mem_verts_compOf (hv hx)⟩⟩⟩⟩

theorem meetingFamily_subset (F W : System α) :
    W.biUnion (meetingPieces F) ⊆ comps F :=
  Finset.biUnion_subset_iff_forall_subset.mpr fun e _ => meetingPieces_subset F e

theorem verts_subset_meetingFamily (hv : verts W ⊆ verts F) :
    verts W ⊆ (W.biUnion (meetingPieces F)).biUnion verts := by
  intro x hx
  have hxf := hv hx
  obtain ⟨e,he,hxe⟩ := Finset.mem_biUnion.mp hx
  have hxc := mem_verts_compOf hxf
  refine Finset.mem_biUnion.mpr ⟨compOf F x, Finset.mem_biUnion.mpr ⟨e,he,?_⟩, hxc⟩
  exact mem_meetingPieces.mpr ⟨mem_comps.mpr ⟨x,hxf,rfl⟩,
    ⟨x,Finset.mem_inter.mpr ⟨hxe,hxc⟩⟩⟩

theorem UsesMarks.mono (hm : UsesMarks H b D) (hw : W ⊆ D) : UsesMarks H b W where
  onVerts := Finset.Subset.trans (verts_mono hw) hm.onVerts
  count x hx := (PA757.deg_mono hw x).trans (hm.count x hx)

theorem UsesMarks.size_le (hm : UsesMarks F b W) :
    (∑ e ∈ W, e.card) ≤ ∑ C ∈ W.biUnion (meetingPieces F), weight C b := by
  rw [← sum_deg_card]
  have hs := meetingFamily_subset F W
  apply le_trans (Finset.sum_le_sum (s := verts W) (f := deg W) (g := b)
    (fun x hx => hm.count x (hm.onVerts hx)))
  have hp := (comps_pairwiseDisjoint F).subset (Finset.coe_subset.mpr hs)
  unfold weight
  rw [← Finset.sum_biUnion hp]
  exact Finset.sum_le_sum_of_subset (verts_subset_meetingFamily hm.onVerts)

theorem UsesMarks.add_joins (hm : UsesMarks H b D) (hs : Splits H b F) :
    UsesMarks F (remark H F b) (D ∪ (H \ F)) where
  onVerts := by
    rw [verts_union, hs.verts_eq]
    exact Finset.union_subset hm.onVerts (verts_mono Finset.sdiff_subset)
  count x hx := by
    rw [remark_apply hx]
    have hm' := hm.count x (verts_mono hs.sub hx)
    unfold deg at *
    rw [Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right hm' _)

theorem Splits.meet_of_meet_joins (hs : Splits H b F)
    (ht : CanMeet F (D ∪ (H \ F))) : CanMeet H D := by
  obtain ⟨T, hFT, hJT⟩ := ht
  refine ⟨T, ⟨?_, hFT.2.trans hs.tau_eq⟩, fun e he => hJT e (Finset.mem_union_left _ he)⟩
  intro e he
  by_cases hf : e ∈ F
  · exact hFT.1 e hf
  exact hJT e (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he,hf⟩))

/-- An assigned demand can be replaced by a point in the assigned piece. -/
theorem canMeet_of_prescribe {k : ℕ}
    (hp : ∀ X ⊆ verts C, X.card ≤ k → CanPrescribe C X)
    (hinc : ∀ e ∈ W, (e ∩ verts C).Nonempty) (hw : W.card ≤ k) :
    CanMeet C W := by
  classical
  let pick : ↥W → α := fun i => Classical.choose (hinc i i.property)
  have hpick (i : ↥W) : pick i ∈ i.val ∩ verts C := Classical.choose_spec (hinc i i.property)
  have hs : W.attach.image pick ⊆ verts C := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_inter.mp (hpick i)).2
  have hk : (W.attach.image pick).card ≤ k := by
    exact Finset.card_image_le.trans (by simpa using hw)
  obtain ⟨T, hT, hX⟩ := hp _ hs hk
  refine ⟨T,hT,fun e he => ?_⟩
  exact ⟨pick ⟨e,he⟩,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hpick ⟨e,he⟩)).1,
    hX (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))⟩⟩

/-- Glue optimal transversals across all pieces. No edge outside F is assumed
covered in advance, so this also handles all joining edges as demands. -/
theorem canMeet_of_piece_meet (ha : InA F) (a : System α → System α)
    (hlocal : ∀ C ∈ comps F, CanMeet C (a C))
    (hhit : ∀ e ∈ D, ∃ C ∈ meetingPieces F e, e ∈ a C) :
    CanMeet F D := by
  classical
  unfold CanMeet at hlocal
  choose! T hT hA using hlocal
  let S := (comps F).biUnion T
  have hs : ∀ C ∈ comps F, T C ⊆ S :=
    fun C hc _ hx => Finset.mem_biUnion.mpr ⟨C,hc,hx⟩
  have hF : IsTransversal F S := by
    intro e he
    have h : e ∈ (comps F).biUnion id := by rw [biUnion_comps ha.edges_nonempty]; exact he
    obtain ⟨C,hc,hec⟩ := Finset.mem_biUnion.mp h
    exact isTransversal_mono (hs C hc) (hT C hc).1 e hec
  have hcard : S.card ≤ tau F := by
    rw [tau_eq_sum_comps ha.edges_nonempty]
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun C hc => (hT C hc).2.le)
  refine ⟨S,⟨hF,hcard.antisymm (tau_le_card hF)⟩,?_⟩
  intro e he
  obtain ⟨C,hc,hec⟩ := hhit e he
  have hc' := meetingPieces_subset F e hc
  exact isTransversal_mono (hs C hc') (hA C hc') e hec

/-- A generic Hall criterion for attaining all demands in minimum size. -/
theorem canMeet_of_capacity (ha : InA F) (cap : System α → ℕ)
    (hp : ∀ C ∈ comps F, ∀ X ⊆ verts C, X.card ≤ cap C → CanPrescribe C X)
    (hall : ∀ W ⊆ D, W.card ≤ ∑ C ∈ W.biUnion (meetingPieces F), cap C) :
    CanMeet F D := by
  obtain ⟨a,hcard,hopt,hit,-⟩ := hall_capacity (meetingPieces F) cap hall
  apply canMeet_of_piece_meet ha a _ hit
  intro C hc
  exact canMeet_of_prescribe (hp C hc)
    (fun e he => (mem_meetingPieces.mp (hopt C e he).2).2) (hcard C)

/-- The capacity-one specialization needs only point availability. -/
theorem canMeet_of_distinct_pieces (ha : InA F)
    (hp : ∀ C ∈ comps F, ∀ x ∈ verts C, Available C x)
    (hall : ∀ W ⊆ D, W.card ≤ (W.biUnion (meetingPieces F)).card) :
    CanMeet F D := by
  apply canMeet_of_capacity ha (fun _ => 1) _ (by simpa using hall)
  intro C hc X hx hk
  rcases X.eq_empty_or_nonempty with he|he
  · obtain ⟨T,hT,-⟩ := exists_tauSet (ha.mono (isClosedIn_of_mem_comps hc).1).edges_nonempty
    exact ⟨T,hT,by simp [he]⟩
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp (le_antisymm hk he.card_pos)
  obtain ⟨T,hT,hxT⟩ := hp C hc x (hx (Finset.mem_singleton_self x))
  exact ⟨T,hT,Finset.singleton_subset_iff.mpr hxT⟩

end PA757
