module

public import Deletion
public import Demands

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Elementary estimates and gluing for marked components.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F A B C D : System α} {x y : α} {b : α → ℕ}
  {M : ℕ}

theorem Earlier.two_anchor_free (he : Earlier α M) (ha : Allowed H)
    (hc : Connected H) (hb : Sufficient H b) (hm : H.card ≤ M)
    (hx : Excess H b ≤ 1) (hw : weight H b ≤ 2) : CutFree H := by
  by_contra hn
  obtain ⟨F,hs⟩ := he.splits_of_cut ha hb hm hn (by omega)
  have hne : F ≠ H := by
    rintro rfl
    exact hn (hs.free F (by rw [comps_eq_singleton hc ha.inA]; simp))
  have hlt : F.card < M := (Finset.card_lt_card
    ((Finset.ssubset_iff_subset_ne.mpr ⟨hs.sub,hne⟩))).trans_le hm
  have hpos := he.excess_nonneg (ha.mono hs.sub) hs.sufficient hlt
  have hcnt := hs.sufficient.two_le_weight
  rw [hs.weight_eq ha.inA] at hcnt
  rw [hs.excess_eq ha.inA, hc.ncomp_eq_one ha.inA] at hpos
  have ht := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs.sub,hne⟩)
  have hf := Finset.card_sdiff_add_card_eq_card hs.sub
  omega

theorem Earlier.component_nonneg (he : Earlier α M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card < M) (hc : C ∈ comps H) : 0 ≤ Excess C b := by
  have h := he.excess_nonneg (ha.component hc) (hb.component hc)
    ((Finset.card_le_card (isClosedIn_of_mem_comps hc).1).trans_lt hm)
  rwa [excess_restrict] at h

theorem Earlier.component_budget (he : Earlier α M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card < M) (hc : C ∈ comps H) : Excess C b ≤ Excess H b := by
  rw [← sum_Excess_comps ha.inA]
  exact Finset.single_le_sum (fun _ h => he.component_nonneg ha hb hm h) hc

theorem Earlier.components_budget (he : Earlier α M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card < M) (hc : C ∈ comps H) (hd : D ∈ comps H) (hne : C ≠ D) :
    Excess C b + Excess D b ≤ Excess H b := by
  have hs : ({C,D} : Finset (System α)) ⊆ comps H :=
    Finset.insert_subset_iff.mpr ⟨hc,Finset.singleton_subset_iff.mpr hd⟩
  rw [← sum_Excess_comps ha.inA, ← Finset.sum_pair (f := fun C => Excess C b) hne]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ h _ => he.component_nonneg ha hb hm h)

theorem Earlier.components_available (he : Earlier α M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card < M) (hx : Excess H b ≤ 10) :
    ∀ C ∈ comps H, ∀ x ∈ verts C, Available C x := by
  intro C hc x hx'
  apply he.available_of_excess (ha.component hc) (connected_component ha.inA hc)
    (hb.component hc) ((Finset.card_le_card (isClosedIn_of_mem_comps hc).1).trans hm.le) _ hx'
  rw [excess_restrict]
  exact (he.component_budget ha hb hm hc).trans hx

theorem closed_complement_disjoint (hc : IsClosedIn H C) :
    Disjoint (verts C) (verts (H \ C)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨e, he, hxe⟩ := in_verts_iff.mp hx'
  obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
  exact hn (hc.2 _ he (Finset.not_disjoint_iff.mpr ⟨x,hxe,hx⟩))

theorem closed_tau_split (ha : InA H) (hc : IsClosedIn H C) :
    tau C + tau (H \ C) = tau H := by
  rw [← tau_union_of_disjoint (ha.mono hc.1).edges_nonempty
    (ha.mono Finset.sdiff_subset).edges_nonempty (closed_complement_disjoint hc),
    Finset.union_comm, Finset.sdiff_union_of_subset hc.1]

theorem closed_tau_combine (ha : InA H) (hc : IsClosedIn H C) {X Y : Finset α}
    (hx : IsTauSet C X) (hy : IsTauSet (H \ C) Y) : IsTauSet H (X ∪ Y) := by
  have ht := transversal_union hx.1 hy.1
  rw [Finset.union_comm, Finset.sdiff_union_of_subset hc.1] at ht
  refine ⟨ht, le_antisymm ?_ (tau_le_card ht)⟩
  exact (Finset.card_union_le X Y).trans
    ((congrArg₂ Nat.add hx.2 hy.2).trans (closed_tau_split ha hc)).le

theorem closed_available_lift (ha : InA H) (hc : IsClosedIn H C) (hx : Available C x) :
    Available H x := by
  obtain ⟨T,ht,hx⟩ := hx
  obtain ⟨P,hp,-⟩ := exists_tauSet (ha.mono (show H \ C ⊆ H from Finset.sdiff_subset)).edges_nonempty
  exact ⟨T ∪ P, closed_tau_combine ha hc ht hp, Finset.mem_union_left _ hx⟩

theorem Earlier.available_global (he : Earlier α M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card < M) (hx : Excess H b ≤ 10) (hv : x ∈ verts H) : Available H x := by
  have hc : compOf H x ∈ comps H := mem_comps.mpr ⟨x,hv,rfl⟩
  exact closed_available_lift ha.inA (isClosedIn_of_mem_comps hc)
    (he.components_available ha hb hm hx _ hc _ (mem_verts_compOf hv))

theorem vertex_comp_unique (hc : C ∈ comps H) (hx : x ∈ verts C) :
    compOf H x = C := by
  have hv := verts_mono (isClosedIn_of_mem_comps hc).1 hx
  have hc' : compOf H x ∈ comps H := mem_comps.mpr ⟨x,hv,rfl⟩
  by_contra hn
  exact Finset.disjoint_left.mp (disjoint_verts_of_comps hc' hc hn) (mem_verts_compOf hv) hx

theorem component_deg (hc : C ∈ comps H) (hx : x ∈ verts C) :
    deg C x = deg H x := by
  have hh := isClosedIn_of_mem_comps hc
  rw [deg_split hh.1 x, deg_zero_of_not_mem (Finset.disjoint_left.mp
    (closed_complement_disjoint hh) hx), Nat.add_zero]

theorem Earlier.component_available_elsewhere (he : Earlier α M) (ha : Allowed H)
    (hb : Sufficient H b) (hm : H.card < M) (hx : Excess H b ≤ 10)
    (hc : C ∈ comps H) (hv : x ∈ verts H) (hn : x ∉ verts C) : Available (H \ C) x := by
  have hc' : compOf H x ∈ comps H := mem_comps.mpr ⟨x,hv,rfl⟩
  have hne : compOf H x ≠ C := fun h => hn (h ▸ mem_verts_compOf hv)
  have hsub : compOf H x ⊆ H \ C := by
    intro e he'
    exact Finset.mem_sdiff.mpr ⟨(isClosedIn_of_mem_comps hc').1 he',
      Finset.disjoint_left.mp (disjoint_of_comps ha.inA.edges_nonempty hc' hc hne) he'⟩
  have hc'' := mem_comps_intermediate ha.inA hc' hsub Finset.sdiff_subset
  exact closed_available_lift (ha.inA.mono Finset.sdiff_subset) (isClosedIn_of_mem_comps hc'')
    (he.components_available ha hb hm hx _ hc' _ (mem_verts_compOf hv))

end PA757
