module

public import InheritRank

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
A joining edge confined to the two reserved components can be met
together with a prescribed anchor on its two-point side.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F W C : System α}
    {b : α → ℕ} {x y z : α} {M L : ℕ} {e : Finset α}

theorem Splits.trapped_le (hs : Splits H b F) (ha : InA H) (hc : Connected H)
    (hu : Excess H b ≤ 6) (he : e ∈ H \ F) (ht : meetingPieces F e ⊆ homes F x y) :
    Excess F (remark H F b) ≤ 4 := by
  have h₁ := hs.excess_rank ha hc
  have h₂ := hs.partial_rank ha hc (Finset.singleton_subset_iff.mpr he) (Finset.singleton_nonempty _)
  rw [Finset.singleton_biUnion, Finset.card_singleton] at h₂
  have h₃ := (Finset.card_le_card ht).trans (homes_le F x y)
  omega

theorem Splits.join_card_margin (hs : Splits H b F) (he : e ∈ H \ F)
    (hC : C ∈ comps F) : C.card + 2 ≤ H.card := by
  obtain ⟨heH,heF⟩ := Finset.mem_sdiff.mp he
  have hlt₁ : F.card < H.card := Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset hs.sub).mpr ⟨e,heH,heF⟩)
  have hlt₂ : C.card < F.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨(isClosedIn_of_mem_comps hC).1, ?_⟩
    intro heq
    apply hs.crosses e he C hC
    rw [heq,hs.verts_eq]
    exact edge_subset_verts heH
  omega

theorem Splits.join_meets_mark (hs : Splits H b F) (ha : Allowed H)
    (he : e ∈ H \ F) (hC : C ∈ comps F) (hz : z ∈ e ∩ verts C) :
    0 < restrictMarks C (remark H F b) z ∧ deg C z ≤ 2 := by
  obtain ⟨hze,hzc⟩ := Finset.mem_inter.mp hz
  have hf := (isClosedIn_of_mem_comps hC).1
  have hv := verts_mono hf hzc
  rw [restrictMarks_apply hzc, remark_apply hv]
  have h1 := one_le_deg (mem_verts_of_mem he hze)
  have h2 := deg_split hs.sub z
  have h3 := ha.subcubic z
  have h4 := PA757.deg_mono hf z
  omega

theorem Low.trapped_joint [Infinite α] (hl : Low α M L) (hi : Earlier α M)
    (ha : Allowed H) (hc : Connected H) (hm : H.card ≤ M) (hn : H.card < L)
    (hs : Splits H b F) (hpc : PieceCaps F (remark H F b)) (hu : Excess H b ≤ 6)
    (he : e ∈ H \ F) (ht : meetingPieces F e ⊆ homes F x y)
    (hC : C ∈ comps F) (hz : z ∈ verts C) (bz : 0 < b z) (dz : deg H z ≤ 2)
    (h2 : 2 ≤ (e ∩ verts C).card) :
    ∃ T, IsTauSet C T ∧ z ∈ T ∧ (e ∩ T).Nonempty := by
  have hha := (ha.mono hs.sub).component hC
  have hhc := (hs.free C hC).connected
  have hkr := hs.sufficient.component hC
  have hle : Excess C (restrictMarks C (remark H F b)) ≤ 4 := by
    rw [excess_restrict]
    exact (hpc.excess_le hC).trans (hs.trapped_le ha.inA hc hu he ht)
  have hmC := hs.join_card_margin he hC
  have hav := hi.available_of_excess hha hhc hkr (by omega) (by omega) hz
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp h2
  obtain ⟨bp,dp⟩ := hs.join_meets_mark ha he hC hp
  obtain ⟨bq,dq⟩ := hs.join_meets_mark ha he hC hq
  obtain ⟨hpe,hpc'⟩ := Finset.mem_inter.mp hp
  obtain ⟨hqe,hqc⟩ := Finset.mem_inter.mp hq
  have hsub := (isClosedIn_of_mem_comps hC).1
  have hz' : 0 < restrictMarks C (remark H F b) z := by
    rw [restrictMarks_apply hz,remark_apply (verts_mono hsub hz)]
    omega
  have dz' := (PA757.deg_mono (Finset.Subset.trans hsub hs.sub) z).trans dz
  have hadj : ¬ (adjGraph C).Adj p q := by
    intro h
    obtain ⟨_,f,hf,hpf,hqf⟩ := adj_iff_incident.mp h
    have hh := eq_of_two_common ha.inA.1 (Finset.mem_sdiff.mp he).1 (hs.sub (hsub hf))
      hpq hpe hqe hpf hqf
    exact (Finset.mem_sdiff.mp he).2 (hh.symm ▸ hsub hf)
  obtain ⟨T,hT,hd⟩ := hl.marked_prescribe_pair hi hha hhc hkr hle (by omega) (by omega)
    hz hpc' hqc hz' bp bq dz' dp dq hav hpq hadj
  obtain ⟨u,hu'⟩ := hd {z} (by simp)
  obtain ⟨huz,huT⟩ := Finset.mem_inter.mp hu'
  obtain ⟨v,hv⟩ := hd {p,q} (by simp)
  obtain ⟨hvp,hvT⟩ := Finset.mem_inter.mp hv
  have hve : v ∈ e := (Finset.insert_subset_iff.mpr ⟨hpe,Finset.singleton_subset_iff.mpr hqe⟩) hvp
  exact ⟨T,hT,Finset.mem_singleton.mp huz ▸ huT,v,Finset.mem_inter.mpr ⟨hve,hvT⟩⟩

theorem Splits.trapped_major (hs : Splits H b F) (ha : InA H)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (he : e ∈ H \ F)
    (ht : meetingPieces F e ⊆ homes F x y) :
    compOf F x ≠ compOf F y ∧
      ∃ C ∈ homes F x y, C ∈ comps F ∧ 2 ≤ (e ∩ verts C).card := by
  have hxf : x ∈ verts F := hs.verts_eq.symm ▸ hx
  have hyf : y ∈ verts F := hs.verts_eq.symm ▸ hy
  have hxC : compOf F x ∈ comps F := mem_comps.mpr ⟨x,hxf,rfl⟩
  have hyC : compOf F y ∈ comps F := mem_comps.mpr ⟨y,hyf,rfl⟩
  have hsub : e ⊆ verts (compOf F x) ∪ verts (compOf F y) := by
    intro z hz
    have hv : z ∈ verts F := hs.verts_eq.symm ▸ mem_verts_of_mem (Finset.mem_sdiff.mp he).1 hz
    have hcm := mem_verts_compOf hv
    have hopt : compOf F z ∈ meetingPieces F e := mem_meetingPieces.mpr
      ⟨mem_comps.mpr ⟨z,hv,rfl⟩,z,Finset.mem_inter.mpr ⟨hz,hcm⟩⟩
    rcases Finset.mem_insert.mp (ht hopt) with h|h
    · exact Finset.mem_union_left _ (h ▸ hcm)
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mp h ▸ hcm)
  constructor
  · intro h
    rw [h, Finset.union_self] at hsub
    exact hs.crosses e he _ hyC hsub
  · have hcov : e ⊆ (e ∩ verts (compOf F x)) ∪ (e ∩ verts (compOf F y)) := by
      intro z hz
      rcases Finset.mem_union.mp (hsub hz) with h|h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz,h⟩)
    have hh := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    rw [ha.1.card3 e (Finset.mem_sdiff.mp he).1] at hh
    by_cases hn : 2 ≤ (e ∩ verts (compOf F x)).card
    · exact ⟨_,Finset.mem_insert_self _ _,hxC,hn⟩
    · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),hyC,by omega⟩

/-- Local obligations on each reserved piece. -/
def HomeCover (H F : System α) (x y : α) (C : System α) (T : Finset α) : Prop :=
  IsTauSet C T ∧ (x ∈ verts C → x ∈ T) ∧ (y ∈ verts C → y ∈ T) ∧
    ∀ e ∈ H \ F, meetingPieces F e ⊆ homes F x y → 2 ≤ (e ∩ verts C).card →
      (e ∩ T).Nonempty

theorem Low.home_choice [Infinite α] (hl : Low α M L) (hi : Earlier α M)
    (ha : Allowed H) (hc : Connected H) (hm : H.card ≤ M) (hn : H.card < L)
    (hs : Splits H b F) (hpc : PieceCaps F (remark H F b)) (hu : Excess H b ≤ 6)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (bx : 0 < b x) (by' : 0 < b y)
    (dx : deg H x ≤ 2) (dy : deg H y ≤ 2) (hne : x ≠ y)
    (hC : C ∈ comps F) (hR : C ∈ homes F x y)
    (hcompat : x ∈ verts C → y ∈ verts C → ¬ Incomp C x y) :
    ∃ T, HomeCover H F x y C T := by
  have single : ∀ z ∈ verts C, 0 < b z → deg H z ≤ 2 →
      ∃ T, IsTauSet C T ∧ z ∈ T ∧ ∀ e ∈ H \ F, meetingPieces F e ⊆ homes F x y →
         2 ≤ (e ∩ verts C).card → (e ∩ T).Nonempty := by
    intro z hz bz dz
    by_cases h : ∃ e ∈ H \ F, meetingPieces F e ⊆ homes F x y ∧ 2 ≤ (e ∩ verts C).card
    · obtain ⟨e,he,ht,h2⟩ := h
      obtain ⟨T,hT,hzT,hmeet⟩ := hl.trapped_joint hi ha hc hm hn hs hpc hu he ht hC hz bz dz h2
      refine ⟨T,hT,hzT,?_⟩
      intro f hf hft _
      rw [hs.only_one_trapped ha.inA hc hpc hu hx hy bx by' hne hf he hft ht]
      exact hmeet
    · have hp := hpc.prescribe C hC {z} (Finset.singleton_subset_iff.mpr hz)
        (by rw [Finset.card_singleton]; exact pieceCapacity_pos _)
      obtain ⟨T,hT,hzT⟩ := prescribe_singleton_iff.mp hp
      exact ⟨T,hT,hzT,fun e he ht h2 => (h ⟨e,he,ht,h2⟩).elim⟩
  by_cases hxc : x ∈ verts C
  · by_cases hyc : y ∈ verts C
    · obtain ⟨T,hT,hsub⟩ := prescribe_pair_iff.mpr (hcompat hxc hyc)
      refine ⟨T,hT,fun _ => hsub (by simp),fun _ => hsub (by simp),?_⟩
      intro e he ht _
      exact ((hs.trapped_major ha.inA hx hy he ht).1
        ((vertex_comp_unique hC hxc).trans (vertex_comp_unique hC hyc).symm)).elim
    · obtain ⟨T,hT,hxT,hmeet⟩ := single x hxc bx dx
      exact ⟨T,hT,fun _ => hxT,fun h => (hyc h).elim,hmeet⟩
  · have hyc : y ∈ verts C := by
      rcases Finset.mem_insert.mp hR with h|h
      · rw [h] at hxc
        exact (hxc (mem_verts_compOf (hs.verts_eq.symm ▸ hx))).elim
      · rw [Finset.mem_singleton.mp h]
        exact mem_verts_compOf (hs.verts_eq.symm ▸ hy)
    obtain ⟨T,hT,hyT,hmeet⟩ := single y hyc by' dy
    exact ⟨T,hT,fun h => (hxc h).elim,fun _ => hyT,hmeet⟩

end PA757
