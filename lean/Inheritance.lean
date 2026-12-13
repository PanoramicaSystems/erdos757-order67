module

public import InheritHome

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Incompatibility between two low anchors descends to a common final piece.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C : System α} {x y : α}
    {b : α → ℕ} {M L : ℕ}

theorem Splits.glue_cover (hs : Splits H b F) (ha : InA H)
    (T : System α → Finset α) (hT : ∀ C ∈ comps F, IsTauSet C (T C))
    (hh : ∀ e ∈ H \ F, ∃ C ∈ comps F, (e ∩ T C).Nonempty) :
    IsTauSet H ((comps F).biUnion T) := by
  have ht : IsTransversal H ((comps F).biUnion T) := by
    intro e he
    have hw : ∃ C ∈ comps F, (e ∩ T C).Nonempty := by
      by_cases hf : e ∈ F
      · have h : e ∈ (comps F).biUnion id := by
          rw [biUnion_comps (ha.mono hs.sub).edges_nonempty]
          exact hf
        obtain ⟨D,hD,heD⟩ := Finset.mem_biUnion.mp h
        exact ⟨D,hD,(hT D hD).1 _ heD⟩
      · exact hh _ (Finset.mem_sdiff.mpr ⟨he,hf⟩)
    obtain ⟨D,hD,z,hz⟩ := hw
    obtain ⟨hze,hzt⟩ := Finset.mem_inter.mp hz
    exact ⟨z,Finset.mem_inter.mpr ⟨hze,Finset.mem_biUnion.mpr ⟨D,hD,hzt⟩⟩⟩
  refine ⟨ht,Nat.le_antisymm ?_ (tau_le_card ht)⟩
  rw [← hs.tau_eq,tau_eq_sum_comps (ha.mono hs.sub).edges_nonempty]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun C hc => (hT C hc).2.le))

theorem Low.pieceCaps_of_split (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hm : H.card < M) (hn : H.card < L) (hu : Excess H b ≤ 10)
    (hs : Splits H b F) : PieceCaps F (remark H F b) := by
  have hF := ha.mono hs.sub
  have ht : ∀ C ∈ comps F, C.card < M :=
    fun _ hC => (hs.component_card_le hC).trans_lt hm
  have hnn : ∀ C ∈ comps F, 0 ≤ U C :=
    fun C hC => he C (hF.component hC) (hs.free C hC) (ht C hC)
  apply hl.pieceCaps he hF hs.sufficient hs.free ht (fun _ hC =>
    (hs.component_card_le hC).trans_lt hn)
  intro C hC
  exact he.available_for_piece (hF.component hC) (hs.free C hC) (ht _ hC).le
    ((hs.piece_excess_le ha.inA hnn hC).trans hu)

theorem Low.terminalInheritance [Infinite α] (hl : Low α M L) (he : Earlier α M) :
    TerminalInheritance α M L := by
  classical
  intro H F b ha hc hb hm hn hu hs x y hx hy bx by' dx dy hi
  have hav := he.available_of_excess ha hc hb (by omega) (by omega) hx
  have hne := hav.ne_of_incomp hi
  have hp := hl.pieceCaps_of_split he ha (by omega) hn (by omega) hs
  by_contra! hnolocal
  obtain ⟨a,hmeet,hhit⟩ := hs.outside_assign ha.inA hc hp hu hx hy bx by' hne
  have hpick : ∀ C ∈ comps F, ∃ T, IsTauSet C T ∧
      (C ∈ homes F x y → HomeCover H F x y C T) ∧
      (C ∉ homes F x y → IsTransversal (a C) T) := by
    intro C hC
    by_cases hR : C ∈ homes F x y
    · obtain ⟨T,hT⟩ := hl.home_choice he ha hc (by omega) hn hs hp hu hx hy bx by'
        dx dy hne hC hR (hnolocal C hC)
      exact ⟨T,hT.1,fun _ => hT,fun h => (h hR).elim⟩
    · obtain ⟨T,hT,h⟩ := hmeet C hC
      exact ⟨T,hT,fun h => (hR h).elim,fun _ => h⟩
  choose! T hT hin hout using hpick
  have hjoin : ∀ e ∈ H \ F, ∃ C ∈ comps F, (e ∩ T C).Nonempty := by
    intro e h
    by_cases hh : meetingPieces F e ⊆ homes F x y
    · obtain ⟨_,C,hR,hC,h2⟩ := hs.trapped_major ha.inA hx hy h hh
      exact ⟨C,hC,(hin C hC hR).2.2.2 e h hh h2⟩
    · obtain ⟨C,hopt,hR,hac⟩ := hhit e h hh
      have hC := (mem_meetingPieces.mp hopt).1
      exact ⟨C,hC,hout C hC hR e hac⟩
  have hxf : x ∈ verts F := hs.verts_eq.symm ▸ hx
  have hyf : y ∈ verts F := hs.verts_eq.symm ▸ hy
  have hX : compOf F x ∈ comps F := mem_comps.mpr ⟨x,hxf,rfl⟩
  have hY : compOf F y ∈ comps F := mem_comps.mpr ⟨y,hyf,rfl⟩
  have hxT := (hin _ hX (by simp [homes])).2.1 (mem_verts_compOf hxf)
  have hyT := (hin _ hY (by simp [homes])).2.2.1 (mem_verts_compOf hyf)
  exact hi _ (hs.glue_cover ha.inA T hT hjoin)
    ⟨Finset.mem_biUnion.mpr ⟨_,hX,hxT⟩,Finset.mem_biUnion.mpr ⟨_,hY,hyT⟩⟩

end PA757
