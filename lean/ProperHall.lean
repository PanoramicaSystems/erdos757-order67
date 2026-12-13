module

public import CapacityBridge
public import JoinOccupancy

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
For a proper splitting of a connected system, a family of at least
three nonsingleton demands always satisfies Hall at excess at most four.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C D W : System α}
  {b : α → ℕ} {M L : ℕ}

theorem Splits.large_hall_four (hs : Splits H b F) (ha : InA H) (hc : Connected H)
    (hj : (H \ F).Nonempty) (hp : PieceCaps F (remark H F b))
    (he : Excess H b ≤ 4) (hm : UsesMarks H b D) (hd : ∀ e ∈ D, 2 ≤ e.card)
    (hw : W ⊆ D ∪ (H \ F)) (h3 : 3 ≤ W.card) :
    W.card ≤ ∑ C ∈ W.biUnion (meetingPieces F), pieceCapacity C := by
  have hsize : ∀ e ∈ W, 2 ≤ e.card := by
    intro e he
    rcases Finset.mem_union.mp (hw he) with h|h
    · exact hd e h
    rw [ha.1.card3 e (Finset.mem_sdiff.mp h).1]
    decide
  have hbound := pair_size_lower hsize
  have hcap := hs.excess_le.trans he
  have hm' := hm.add_joins hs
  by_cases hbig : W.card + 4 ≤ ∑ e ∈ W, e.card
  · exact hp.hall_of_size (hm'.mono hw) (by omega)
  have hjw : ∀ e ∈ H \ F, e ∉ W := by
    intro e he' heW
    have h₁ := pair_size_lower (W := W.erase e)
      (fun _ h => hsize _ (Finset.mem_erase.mp h).2)
    have h₂ := Finset.sum_erase_add W Finset.card heW
    rw [ha.1.card3 e (Finset.mem_sdiff.mp he').1] at h₂
    rw [Finset.card_erase_of_mem heW] at h₁
    omega
  obtain ⟨e,heW⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨C,hC⟩ := meetingPieces_nonempty
    (Finset.card_pos.mp (show 0 < e.card by have := hsize e heW; omega))
    (Finset.Subset.trans (edge_subset_verts heW) (hm'.mono hw).onVerts)
  have hCN : C ∈ W.biUnion (meetingPieces F) := Finset.mem_biUnion.mpr ⟨e,heW,hC⟩
  obtain ⟨f,hf,hfC⟩ := hs.join_touches hc hj (mem_meetingPieces.mp hC).1
  have hf' : f ∈ (D ∪ (H \ F)) \ W :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hf,hjw f hf⟩
  have hpos : 1 ≤ occupancy (W.biUnion (meetingPieces F)) (deg ((D ∪ (H \ F)) \ W)) :=
    (weight_deg_pos hf' hfC).trans (Finset.single_le_sum
      (f := fun C => weight C (deg ((D ∪ (H \ F)) \ W))) (fun _ _ => Nat.zero_le _) hCN)
  have hres := hm'.occupancy_residual hw
  have hocc := hp.occupancy_capacity (meetingFamily_subset F W)
  omega

theorem Splits.meet_four (hs : Splits H b F) (ha : InA H) (hc : Connected H)
    (hj : (H \ F).Nonempty) (hp : PieceCaps F (remark H F b))
    (he : Excess H b ≤ 4) (hm : UsesMarks H b D) (hd : ∀ e ∈ D, 2 ≤ e.card)
    (hpair : ∀ W ⊆ D, W.card = 2 → ∀ C ∈ comps F, verts W ⊆ verts C → CanMeet C W) :
    CanMeet H D := by
  let V := D ∪ (H \ F)
  let Accept := fun C W => C ∈ comps F → CanMeet C W
  have hv : UsesMarks F (remark H F b) V := hm.add_joins hs
  have hopt : ∀ e ∈ V, (meetingPieces F e).Nonempty := by
    intro e he
    refine meetingPieces_nonempty ?_ (Finset.Subset.trans (edge_subset_verts he) hv.onVerts)
    rcases Finset.mem_union.mp he with h|h
    · exact Finset.card_pos.mp (by have := hd e h; omega)
    exact ha.edges_nonempty e (Finset.mem_sdiff.mp h).1
  have hlocal : ∀ C, ∀ W ⊆ V, (∀ e ∈ W, C ∈ meetingPieces F e) →
      W.card ≤ pieceCapacity C → Accept C W := by
    intro C W _ ho hk hC
    exact canMeet_of_prescribe (hp.prescribe C hC)
      (fun e he => (mem_meetingPieces.mp (ho e he)).2) hk
  have hex : ∀ W ⊆ V, W.card = 2 → ∀ C, W.biUnion (meetingPieces F) = {C} →
      pieceCapacity C = 1 → Accept C W := by
    intro W hw hw2 C hsole _ hC
    have hW := verts_subset_meetingFamily (hv.mono hw).onVerts
    rw [hsole,Finset.singleton_biUnion] at hW
    apply hpair W _ hw2 C hC hW
    intro e he
    exact (Finset.mem_union.mp (hw he)).resolve_right
      (fun hj' => hs.crosses e hj' C hC (Finset.Subset.trans (edge_subset_verts he) hW))
  obtain ⟨a,hfit,hhit⟩ := hall_capacity_pair_exception (meetingPieces F)
    pieceCapacity Accept hopt pieceCapacity_pos hlocal hex
    (fun _ hw h3 => hs.large_hall_four ha hc hj hp he hm hd hw h3)
  exact hs.meet_of_meet_joins (canMeet_of_piece_meet hp.inA a hfit hhit)

end PA757
