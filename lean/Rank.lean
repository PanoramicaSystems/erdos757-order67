module

public import CapacityBridge

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Rank bounds for joining edges. These follow from the component change on
erasing a triple, avoiding any auxiliary multigraph representation.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C D J : System α} {b : α → ℕ}
  {M L : ℕ} {e : Finset α}

theorem closed_verts_disjoint (hc : IsClosedIn H C) :
    Disjoint (verts C) (verts (H \ C)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨g,hg,hxg⟩ := in_verts_iff.mp hy
  obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp hg
  exact hn (hc.2 g hg (Finset.not_disjoint_iff.mpr ⟨x,hxg,hx⟩))

theorem ncomp_erase_general (ha : InA H) (he : e ∈ H) :
    ncomp (H.erase e) ≤ ncomp H + 2 := by
  have hmem : e ∈ (comps H).biUnion id := by rw [biUnion_comps ha.edges_nonempty]; exact he
  obtain ⟨C,hc,hec⟩ := Finset.mem_biUnion.mp hmem
  have hclosed := isClosedIn_of_mem_comps hc
  have hv := closed_verts_disjoint hclosed
  have hde : H.erase e = C.erase e ∪ (H \ C) := by
    change e ∈ C at hec
    have hs := hclosed.1
    ext g
    simp only [Finset.mem_erase,Finset.mem_union,Finset.mem_sdiff]
    grind
  have hsum : ncomp H = ncomp C + ncomp (H \ C) := by
    rw [← ncomp_union_of_disjoint hv, Finset.union_comm, Finset.sdiff_union_of_subset hclosed.1]
  have hsub := verts_mono (Finset.erase_subset e C)
  have h1 := ncomp_of_mem_comps hc
  have h2 := ncomp_erase_le h1 hec (ha.edges_nonempty e he)
  have h3 : (e ∩ verts (C.erase e)).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (ha.1.card3 e he).le
  rw [hde,ncomp_union_of_disjoint (Disjoint.mono_left hsub hv)]
  omega

theorem ncomp_subsystem_le (ha : InA H) (hf : F ⊆ H) :
    ncomp F ≤ ncomp H + 2 * (H \ F).card := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    rcases (H \ F).eq_empty_or_nonempty with he|he
    · have hEq := Finset.Subset.antisymm hf (Finset.sdiff_eq_empty_iff_subset.mp he)
      subst F
      simp
    obtain ⟨e,he⟩ := he
    obtain ⟨heH,heF⟩ := Finset.mem_sdiff.mp he
    have hsub : F ⊆ H.erase e :=
      fun g hg => Finset.mem_erase.mpr ⟨fun h => heF (h ▸ hg), hf hg⟩
    have hi := ih (H.erase e) (Finset.erase_ssubset heH) (ha.mono (Finset.erase_subset e H)) hsub
    have h1 := ncomp_erase_general ha heH
    have h2 := Finset.card_erase_add_one heH
    have h3 := Finset.card_sdiff_add_card_eq_card hsub
    have h4 := Finset.card_sdiff_add_card_eq_card hf
    omega

theorem Splits.rank_nonneg (hs : Splits H b F) (ha : InA H) (hc : Connected H) :
    ncomp F ≤ 2 * (H \ F).card + 1 := by
  have h := ncomp_subsystem_le ha hs.sub
  rw [hc.ncomp_eq_one ha, Nat.add_comm] at h
  exact h

theorem Splits.excess_rank (hs : Splits H b F) (ha : InA H) (hc : Connected H) :
    Excess F (remark H F b) =
      Excess H b - 2 * (2 * ((H \ F).card : ℤ) - ncomp F + 1) := by
  rw [hs.excess_eq ha, hc.ncomp_eq_one ha]
  omega

theorem Splits.joins_nonempty (hs : Splits H b F) (ha : InA H)
    (hc : Connected H) (hn : ¬ CutFree H) : (H \ F).Nonempty := by
  by_contra! h0
  have hEq : F = H := Finset.Subset.antisymm hs.sub (Finset.sdiff_eq_empty_iff_subset.mp h0)
  subst F
  have hcard : (comps H).card = 1 := (ncomp_eq_card_comps H).symm.trans (hc.ncomp_eq_one ha)
  obtain ⟨C,hC⟩ := Finset.card_eq_one.mp hcard
  have hU := biUnion_comps ha.edges_nonempty
  rw [hC, Finset.singleton_biUnion, id_eq] at hU
  subst C
  exact hn (hs.free H (by rw [hC]; simp))

/-- The earlier two-anchor corollary of the incidence count. -/
theorem Earlier.cutFree_of_two_marks (he : Earlier α M) (ha : Allowed H)
    (hc : Connected H) (hb : Sufficient H b) (hm : H.card < M)
    (hw : weight H b = 2) (hx : Excess H b ≤ 1) :
    CutFree H := by
  obtain ⟨F,hs⟩ := he.splits ha hb hm (by omega)
  have hnn := he.excess_nonneg (ha.mono hs.sub) hs.sufficient
    ((Finset.card_le_card hs.sub).trans_lt hm)
  have hr := hs.excess_rank ha.inA hc
  have h2 := hs.sufficient.two_le_weight
  rw [hs.weight_eq ha.inA] at h2
  by_contra hn
  have := (hs.joins_nonempty ha.inA hc hn).card_pos
  omega

theorem Connected.eq_of_closed (hc : Connected H) (hs : IsClosedIn H C) (hn : C.Nonempty) :
    C = H := by
  rcases (H \ C).eq_empty_or_nonempty with he|he
  · exact Finset.Subset.antisymm hs.1 (Finset.sdiff_eq_empty_iff_subset.mp he)
  have hd : Disjoint C (H \ C) :=
    Finset.disjoint_left.mpr fun _ hh hm => (Finset.mem_sdiff.mp hm).2 hh
  have hp := hc.2 C (H \ C) hn he hd (by rw [Finset.union_comm,Finset.sdiff_union_of_subset hs.1])
  rw [Finset.disjoint_iff_inter_eq_empty.mp (closed_verts_disjoint hs),
    Finset.card_empty] at hp
  omega

theorem Splits.join_touches (hs : Splits H b F) (hc : Connected H)
    (hj : (H \ F).Nonempty) (hC : C ∈ comps F) :
    ∃ e ∈ H \ F, (e ∩ verts C).Nonempty := by
  by_contra! hnone
  have hclosed := isClosedIn_of_mem_comps hC
  have hcl : IsClosedIn H C := by
    refine ⟨Finset.Subset.trans hclosed.1 hs.sub, ?_⟩
    intro e he hmeet
    have hf : e ∈ F := by
      by_contra hx
      obtain ⟨x,hxe,hxc⟩ := Finset.not_disjoint_iff.mp hmeet
      have hem := hnone e (Finset.mem_sdiff.mpr ⟨he,hx⟩)
      exact (show x ∉ e ∩ verts C by simp [hem]) (Finset.mem_inter.mpr ⟨hxe,hxc⟩)
    exact hclosed.2 e hf hmeet
  have hEq := hc.eq_of_closed hcl (nonempty_of_mem_comps hC)
  obtain ⟨e,he⟩ := hj
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
  exact hn (hclosed.1 (hEq.symm ▸ he))

theorem Splits.join_escapes (hs : Splits H b F) (hc : Connected H)
    {N : Finset (System α)} (hN : N ⊆ comps F) (hpos : N.Nonempty)
    (hJ : J ⊂ H \ F) (hv : verts J ⊆ N.biUnion verts) :
    ∃ C ∈ N, ∃ e ∈ (H \ F) \ J, (e ∩ verts C).Nonempty := by
  by_contra! hnone
  let G := N.biUnion id ∪ J
  have hg : G ⊆ H := by
    refine Finset.union_subset ?_ (Finset.Subset.trans hJ.1 Finset.sdiff_subset)
    exact Finset.biUnion_subset_iff_forall_subset.mpr fun _ hh =>
      Finset.Subset.trans (isClosedIn_of_mem_comps (hN hh)).1 hs.sub
  have hgv : verts G ⊆ N.biUnion verts := by
    unfold G
    rw [verts_union]
    apply Finset.union_subset _ hv
    intro x hx
    obtain ⟨e,he,hxe⟩ := in_verts_iff.mp hx
    obtain ⟨C,hc,hec⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨C,hc,mem_verts_of_mem hec hxe⟩
  have hclosed : IsClosedIn H G := by
    refine ⟨hg, ?_⟩
    intro e he hmeet
    obtain ⟨x,hxe,hxg⟩ := Finset.not_disjoint_iff.mp hmeet
    obtain ⟨C,hc,hxc⟩ := Finset.mem_biUnion.mp (hgv hxg)
    by_cases hf : e ∈ F
    · have hce := (isClosedIn_of_mem_comps (hN hc)).2 e hf
        (Finset.not_disjoint_iff.mpr ⟨x,hxe,hxc⟩)
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C,hc,hce⟩)
    apply Finset.mem_union_right
    by_contra hj
    have hem := hnone C hc e (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨he,hf⟩,hj⟩)
    exact (show x ∉ e ∩ verts C by simp [hem]) (Finset.mem_inter.mpr ⟨hxe,hxc⟩)
  obtain ⟨C,hc⟩ := hpos
  obtain ⟨e,he⟩ := nonempty_of_mem_comps (hN hc)
  have hne : G.Nonempty := ⟨e, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C,hc,he⟩)⟩
  have hEq := Connected.eq_of_closed ‹Connected H› hclosed hne
  apply hJ.2
  intro g hh
  obtain ⟨hgh,hgf⟩ := Finset.mem_sdiff.mp hh
  have hhg : g ∈ G := hEq.symm ▸ hgh
  rcases Finset.mem_union.mp hhg with hi | hi
  · obtain ⟨C,hc,hgc⟩ := Finset.mem_biUnion.mp hi
    exact (hgf ((isClosedIn_of_mem_comps (hN hc)).1 hgc)).elim
  · exact hi

end PA757
