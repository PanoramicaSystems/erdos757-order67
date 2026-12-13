module

public import FourReplace
public import Inheritance
public import Rank

/-!
Pan Arabica Systems, private, 12 December 2026.
Splitting an anchored system through a distinguished leaf.
-/
@[expose] public section
open E757
namespace PA757.Four
variable {α : Type*} [DecidableEq α] {L F D C : System α} {J : Finset α}
    {i j q : α} {M : ℕ} {b : α → ℕ}

private theorem weight_join (hs : Splits L b F) (hc : Connected L)
    (hj : (L \ F).Nonempty) (hd : D ∈ comps F) :
    weight D b + 1 ≤ weight D (remark L F b) := by
  obtain ⟨e,he,x,hx⟩ := hs.join_touches hc hj hd
  obtain ⟨hxe,hxd⟩ := Finset.mem_inter.mp hx
  have hw : weight D (remark L F b) = weight D b + weight D (deg (L \ F)) := by
    unfold weight
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ hp =>
      remark_apply (verts_mono (isClosedIn_of_mem_comps hd).1 hp))
  rw [hw]
  exact Nat.add_le_add_left ((one_le_deg (mem_verts_of_mem he hxe)).trans
    (Finset.single_le_sum (f := deg (L \ F)) (fun _ _ => Nat.zero_le _) hxd)) _

/-- The leaf belongs to a piece which retains its two old marks and gains
at least one mark at a joining edge. Its potential is positive as well. -/
theorem leaf_piece (hl : Low α M (M+1)) (ha : Allowed L) (hc : Connected L)
    (hm : L.card < M) (hn : ¬ CutFree L) (hs : Splits L (pins J) F)
    (he : ({i,j,q} : Finset α) ∈ L) (hq : deg L q = 1) (hi : i ∈ J) (hj : j ∈ J) :
    ∃ D ∈ comps F, ({i,j,q} : Finset α) ∈ D ∧
       0 < U D ∧ 2 ≤ weight D (pins J) ∧
       weight D (pins J) + 1 ≤ weight D (remark L F (pins J)) ∧
       2 ≤ Excess D (remark L F (pins J)) := by
  have hqF : q ∈ verts F := by rw [hs.verts_eq]; exact mem_verts_of_mem he (by simp)
  let D := compOf F q
  have hd : D ∈ comps F := mem_comps.mpr ⟨q,hqF,rfl⟩
  have hqd : q ∈ verts D := mem_verts_compOf hqF
  have hsub : D ⊆ L := Finset.Subset.trans (isClosedIn_of_mem_comps hd).1 hs.sub
  obtain ⟨f,hf,hqf⟩ := in_verts_iff.mp hqd
  have hed : ({i,j,q} : Finset α) ∈ D :=
    leaf_only hq he (by simp) (hsub hf) hqf ▸ hf
  have hq' : deg D q = 1 :=
    le_antisymm ((deg_mono hsub q).trans hq.le) (one_le_deg hqd)
  have hv : 0 < U D := by
    by_contra! hu
    exact (hl (ha.mono hsub) (hs.free D hd)
      ((Finset.card_le_card hsub).trans_lt (by omega))).noLeaf hu q hq'
  have hw : 2 ≤ weight D (pins J) := by
    rw [pins_card]
    exact Finset.one_lt_card.mpr ⟨i,Finset.mem_inter.mpr
      ⟨mem_verts_of_mem hed (by simp),hi⟩,j,
      Finset.mem_inter.mpr ⟨mem_verts_of_mem hed (by simp),hj⟩,(triple_ne ha.inA.1 he).1⟩
  have hj' := weight_join hs hc (hs.joins_nonempty ha.inA hc hn) hd
  exact ⟨D,hd,hed,hv,hw,hj',by rw [Excess_eq,ncomp_of_mem_comps hd]; omega⟩

theorem marked_leaf_free (hl : Low α M (M+1)) (ht : Earlier α M)
    (ha : Allowed L) (hc : Connected L) (hb : Sufficient L (pins J))
    (hm : L.card < M) (hw : weight L (pins J) ≤ 3) (hx : Excess L (pins J) ≤ 3)
    (he : ({i,j,q} : Finset α) ∈ L) (hq : deg L q = 1) (hi : i ∈ J) (hj : j ∈ J) :
    CutFree L := by
  by_contra hn
  obtain ⟨F,hs⟩ := ht.splits ha hb hm (by omega)
  have hp := hl.pieceCaps_of_split ht ha hm (by omega) (by omega) hs
  obtain ⟨D,hd,_,_,hd₁,hd₂,he'⟩ := leaf_piece hl ha hc hm hn hs he hq hi hj
  have htot : 2 * ncomp F < weight F (remark L F (pins J)) := by
    rw [←sum_weight_comps hp.inA,ncomp_eq_card_comps,Nat.mul_comm]
    have hsum := Finset.sum_lt_sum (s := comps F) (f := fun _ => 2)
      (g := fun C => weight C (remark L F (pins J))) hp.anchors
      ⟨D,hd,by omega⟩
    simpa only [Finset.sum_const,smul_eq_mul] using hsum
  have hnn := hp.excess_le hd
  have hr := hs.excess_rank ha.inA hc
  have nh := (hs.joins_nonempty ha.inA hc hn).card_pos
  rw [hs.weight_eq ha.inA] at htot
  omega

private theorem rest_choice (hp : PieceCaps F b) (he : Excess F b ≤ 2)
    (hd : D ∈ comps F) (hb : 2 ≤ Excess D b) (hq : q ∈ verts D) (hc : C ∈ comps F) :
    ∃ T, IsTauSet C T ∧ (C = D → q ∈ T) ∧
      (C ≠ D → ∀ x ∈ verts C, 0 < b x → x ∈ T) := by
  by_cases hcd : C = D
  · subst C
    obtain ⟨T,ht,hq'⟩ := hp.prescribe D hd {q} (Finset.singleton_subset_iff.mpr hq)
      (by rw [Finset.card_singleton]; exact pieceCapacity_pos _)
    exact ⟨T,ht,fun _ => Finset.singleton_subset_iff.mp hq',by simp⟩
  have hsum := hp.excess_subset (P := {C,D})
    (Finset.insert_subset_iff.mpr ⟨hc,Finset.singleton_subset_iff.mpr hd⟩)
  rw [Finset.sum_pair hcd] at hsum
  let X := (verts C).filter (fun x => 0 < b x)
  have hw : X.card ≤ weight C b := by
    unfold X weight
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro x hx
    split <;> omega
  have hv := hp.weight_le hc
  obtain ⟨T,ht,hsub⟩ := hp.prescribe C hc X (Finset.filter_subset _ _) (by omega)
  exact ⟨T,ht,fun eq => (hcd eq).elim,fun _ x hx hbx => hsub (Finset.mem_filter.mpr ⟨hx,hbx⟩)⟩


private theorem joint (hs : Splits L b F) (ha : InA L)
    (hp : PieceCaps F (remark L F b)) (he : Excess L b ≤ 2)
    (hd : D ∈ comps F) (hb : 2 ≤ Excess D (remark L F b)) (hq : q ∈ verts D) :
    ∃ T, IsTauSet L T ∧ q ∈ T ∧ ∀ x ∈ verts L, 0 < b x → x ∉ verts D → x ∈ T := by
  classical
  have ht : ∀ C ∈ comps F, ∃ T, IsTauSet C T ∧ (C = D → q ∈ T) ∧
      (C ≠ D → ∀ x ∈ verts C, 0 < remark L F b x → x ∈ T) :=
    fun _ hc => rest_choice hp (hs.excess_le.trans he) hd hb hq hc
  choose! T hT hq' hX using ht
  have outside : ∀ x ∈ verts L, 0 < remark L F b x → x ∉ verts D →
      ∃ C ∈ comps F, x ∈ T C := by
    intro x hx hm ho
    have hf : x ∈ verts F := hs.verts_eq.symm ▸ hx
    have hC : compOf F x ∈ comps F := mem_comps.mpr ⟨x,hf,rfl⟩
    have hxc := mem_verts_compOf hf
    exact ⟨_,hC,hX _ hC (fun eq => ho (eq ▸ hxc)) x hxc hm⟩
  have hit : ∀ e ∈ L \ F, ∃ C ∈ comps F, (e ∩ T C).Nonempty := by
    intro e he'
    obtain ⟨x,hxe,hxd⟩ := Finset.not_subset.mp (hs.crosses e he' D hd)
    have hx := mem_verts_of_mem (Finset.mem_sdiff.mp he').1 hxe
    have hxf : x ∈ verts F := hs.verts_eq.symm ▸ hx
    have hdeg := one_le_deg (mem_verts_of_mem he' hxe)
    obtain ⟨C,hc,hxt⟩ := outside x hx (by rw [remark_apply hxf]; omega) hxd
    exact ⟨C,hc,x,Finset.mem_inter.mpr ⟨hxe,hxt⟩⟩
  refine ⟨_,hs.glue_cover ha T hT hit,Finset.mem_biUnion.mpr ⟨_,hd,hq' _ hd rfl⟩,?_⟩
  intro x hx hm ho
  have hxf : x ∈ verts F := hs.verts_eq.symm ▸ hx
  exact Finset.mem_biUnion.mpr (outside x hx (by rw [remark_apply hxf]; omega) ho)

theorem Replacement.two {I : Finset α} {R : System α} {p : α}
    (h : Replacement R L I i j p q M) (hl : Low α M (M+1)) : ncomp L = 2 := by
  have hk : 0 < ncomp L := by
    rw [ncomp_eq_card_comps]
    exact Finset.card_pos.mpr ⟨compOf L q,mem_comps.mpr
      ⟨q,mem_verts_of_mem h.edge (by simp),rfl⟩⟩
  have hk' := h.sufficient.two_le_weight
  rw [h.weight_eq] at hk'
  by_contra hn
  have hk₁ : ncomp L = 1 := by omega
  have hc := connected_of_ncomp h.allowed.inA hk₁
  have hm : L.card < M := by have := h.size; omega
  have ht := h.residue.earlier
  have hnc : ¬ CutFree L := fun hc' => by
    have := ht L h.allowed hc' hm
    have := h.value
    omega
  have hx := h.excess
  obtain ⟨F,hs⟩ := ht.splits h.allowed h.sufficient hm (by omega)
  have hp := hl.pieceCaps_of_split ht h.allowed hm (by omega) (by omega) hs
  obtain ⟨D,hd,hed,hu,hw,hj,hE⟩ := leaf_piece hl h.allowed hc hm hnc hs h.edge h.leaf
    (Finset.mem_insert_of_mem h.left) (Finset.mem_insert_of_mem h.right)
  obtain ⟨T,hT,hq,hX⟩ := joint hs h.allowed.inA hp (by omega) hd hE
    (show q ∈ verts D from mem_verts_of_mem hed (by simp))
  have hmark : verts D ∩ insert p I = {i,j} := by
    have he := (hp.excess_le hd).trans hs.excess_le
    rw [Excess_eq,ncomp_of_mem_comps hd] at he
    rw [pins_card] at hj
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr
        ⟨mem_verts_of_mem hed (by simp),Finset.mem_insert_of_mem h.left⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
          ⟨mem_verts_of_mem hed (by simp),Finset.mem_insert_of_mem h.right⟩)⟩
    · rw [Finset.card_pair h.ne.1]
      omega
  have hfar : ∀ x ∈ insert p I, x ∉ ({i,j} : Finset α) → x ∈ T := by
    intro x hx hn'
    exact hX x (h.sub hx) (pins_pos.mpr hx)
      (fun hx' => hn' (hmark ▸ (Finset.mem_inter.mpr ⟨hx',hx⟩ : x ∈ verts D ∩ insert p I)))
  have hrest : ¬ I ⊆ ({i,j} : Finset α) := by
    intro hsub
    have := Finset.card_le_card hsub
    rw [h.residue.card,Finset.card_pair h.ne.1] at this
    omega
  obtain ⟨x,hx,hnx⟩ := Finset.not_subset.mp hrest
  exact h.cannot hT (hfar p (Finset.mem_insert_self _ _) (by simp [h.ne.2.1.symm,
    h.ne.2.2.symm])) hq hx (hfar x (Finset.mem_insert_of_mem hx) hnx)

end PA757.Four
