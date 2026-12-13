module

public import TripleAPI
public import TripleMerge
public import OppositeCorner

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Section 5. A low point on an edge of three mutually incompatible points.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F A B C : System α}
    {r p q z : α} {e f : Finset α} {M : ℕ}

/-- A single added triple cannot connect two separated nonempty systems
to make a system without a cut. -/
theorem CutFree.no_single_bridge (hc : CutFree H) (ha : InA H)
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B)
    (hv : Disjoint (verts A) (verts B)) (hf : f ∉ A ∪ B)
    (hu : insert f (A ∪ B) = H) : False := by
  have ht : ∀ X Y : System α, X.Nonempty → Disjoint X Y →
      Disjoint (verts X) (verts Y) → f ∉ X ∪ Y → insert f (X ∪ Y) = H →
      2 ≤ (verts X ∩ f).card := by
    intro X Y hX hxy hv' hf' hu'
    have hfx : f ∉ X := fun h => hf' (Finset.mem_union_left _ h)
    have hD : Disjoint X (insert f Y) :=
      Finset.disjoint_insert_right.mpr ⟨hfx,hxy⟩
    have heq : X ∪ insert f Y = H := by
      rw [Finset.union_insert,hu']
    have h := hc.2 _ _ hX (Finset.insert_nonempty _ _) hD heq
    rw [verts_insert] at h
    apply h.trans
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨hx,(Finset.mem_union.mp hx').resolve_right
      (Finset.disjoint_left.mp hv' hx)⟩
  have h1 := ht A B hA hd hv hf hu
  have h2 := ht B A hB hd.symm hv.symm (by rwa [Finset.union_comm])
    (by rwa [Finset.union_comm])
  have hs : (verts A ∩ f) ∪ (verts B ∩ f) ⊆ f :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have h3 := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint (hv.mono Finset.inter_subset_left
    Finset.inter_subset_left),ha.1.card3 f (by rw [← hu]; simp)] at h3
  omega

/-- For a degree-two deletion, a link living in one component forces
that component to be the whole residue. -/
theorem CutFree.internal_link (hc : CutFree H) (ha : InA H)
    (dr : deg H r = 2) (he : ({r,p,q} : Finset α) ∈ H)
    (hC : C ∈ comps (del H {r})) (hp : p ∈ verts C) (hq : q ∈ verts C) :
    ncomp (del H {r}) = 1 := by
  let F := del H {r}
  let e : Finset α := {r,p,q}
  have hsub : F ⊆ H := del_subset H {r}
  have hsize : (H \ F).card = 2 := (single_loss_eq H r).trans dr
  have hme : e ∈ H \ F := Cross.mem_removed he (by simp [e])
  obtain ⟨f,hf,hne,heq⟩ := card_two_other hsize hme
  have hcl : IsClosedIn F C := isClosedIn_of_mem_comps hC
  rcases (F \ C).eq_empty_or_nonempty with hnil|hB
  · have h := Finset.Subset.antisymm hcl.1 (Finset.sdiff_eq_empty_iff_subset.mp hnil)
    change ncomp F = 1
    rw [← h]
    exact ncomp_of_mem_comps hC
  have hd : Disjoint (insert e C) (F \ C) := by
    apply Finset.disjoint_insert_left.mpr
    exact ⟨fun h => (Finset.mem_sdiff.mp hme).2 (Finset.mem_sdiff.mp h).1,
      Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h⟩
  have hv : Disjoint (verts (insert e C)) (verts (F \ C)) := by
    have hdv := closed_complement_disjoint hcl
    rw [verts_insert]
    apply Finset.disjoint_union_left.mpr
    refine ⟨Finset.disjoint_left.mpr ?_,hdv⟩
    intro x hx hx'
    simp only [e,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact Finset.disjoint_left.mp (disjoint_verts_del H {x})
        (verts_mono Finset.sdiff_subset hx') (by simp)
    · exact Finset.disjoint_left.mp hdv hp hx'
    · exact Finset.disjoint_left.mp hdv hq hx'
  apply False.elim
  apply hc.no_single_bridge (f := f) ha (Finset.insert_nonempty _ _) hB hd hv
  · rw [Finset.insert_union,Finset.union_sdiff_of_subset hcl.1]
    exact fun h => (Finset.mem_insert.mp h).elim hne (Finset.mem_sdiff.mp hf).2
  rw [Finset.insert_union,Finset.union_sdiff_of_subset hcl.1,Finset.insert_comm]
  have hh := Finset.sdiff_union_of_subset hsub
  rw [heq,Finset.insert_union,Finset.singleton_union] at hh
  exact hh

structure TripleSetup (H : System α) (M : ℕ) : Prop where
  earlier : Earlier α M
  low : Low α M (M+1)
  tools : SmallTools α M (M+1)
  allowed : Allowed H
  free : CutFree H
  order : H.card + 4 ≤ M
  value : U H ≤ 5
  many : H.card ≠ 1

namespace TripleSetup

variable (h : TripleSetup H M)
include h

theorem not_double (he : e ∈ H) (hp : p ∈ e) (hq : q ∈ e) (hpq : p ≠ q)
    (dp : deg H p = 1) (dq : deg H q = 1) : False := by
  apply h.many
  rw [h.free.double_leaf h.allowed.inA he hp hq hpq dp dq,Finset.card_singleton]

/-- Two incompatible partners on a common edge force a low point to be
a leaf. The stronger excess estimate is needed when both partners survive
in one component. -/
theorem leaf_on_edge [Infinite α] (he : ({r,p,q} : Finset α) ∈ H)
    (dr : deg H r ≤ 2) (ip : Incomp H r p) (iq : Incomp H r q) :
    deg H r = 1 := by
  obtain ⟨rp,rq,pq⟩ := triple_ne h.allowed.inA.1 he
  have hr := mem_verts_of_mem he (show r ∈ _ by simp)
  have hm := h.order
  have hu := h.value
  have hd := one_le_deg hr
  by_contra hr'
  have dr2 : deg H r = 2 := by omega
  have hav := h.earlier.available_of_U h.allowed h.free (by omega) (by omega) hr
  have np := hav.forces_absence h.allowed.inA ip
  have nq := hav.forces_absence h.allowed.inA iq
  have dp := Cross.incident_deg h.allowed.inA he (by simp) (by simp) rp
  have dq := Cross.incident_deg h.allowed.inA he (by simp) (by simp) rq
  have mf := card_eq_card_del_add_deg H r
  have ha := h.allowed.mono (del_subset H {r})
  have hs := h.free.remark (del_strict hr)
  obtain ⟨_,h1,h2⟩ := h.earlier.one_del h.allowed h.free (by omega) hr
  have enough : 10 < Excess (del H {r}) (remark H (del H {r}) 0) := by
    by_contra! hle
    have both := h.not_double he (by simp) (by simp) pq
    have bp : deg H p = 1 := by
      by_contra hne
      exact np (h.earlier.available_global ha hs (by omega) hle
        (mem_verts_of_deg_pos (by omega)))
    have bq : deg H q ≠ 1 := both bp
    exact nq (h.earlier.available_global ha hs (by omega) hle
      (mem_verts_of_deg_pos (by omega)))
  have hp := survives_delete (mem_verts_of_mem he (by simp)) rp (by omega)
  have hq := survives_delete (mem_verts_of_mem he (by simp)) rq (by omega)
  have mp : 0 < remark H (del H {r}) 0 p := by
    rw [remark_apply hp,Pi.zero_apply,Nat.zero_add]
    exact one_le_deg (mem_verts_of_mem (Cross.mem_removed he (by simp)) (by simp))
  have mq : 0 < remark H (del H {r}) 0 q := by
    rw [remark_apply hq,Pi.zero_apply,Nat.zero_add]
    exact one_le_deg (mem_verts_of_mem (Cross.mem_removed he (by simp)) (by simp))
  have hdp := h.allowed.subcubic p
  have hdq := h.allowed.subcubic q
  have hcost := Low.expensive h.low h.earlier ha hs (by omega) (by omega)
    hp hq pq mp mq (by omega) (by omega) np nq
  let F := del H {r}
  have hA : compOf F p ∈ comps F := mem_comps.mpr ⟨p,hp,rfl⟩
  have hB : compOf F q ∈ comps F := mem_comps.mpr ⟨q,hq,rfl⟩
  have hpA := mem_verts_compOf hp
  have hqB := mem_verts_compOf hq
  by_cases hAB : compOf F p = compOf F q
  · have hk := h.free.internal_link h.allowed.inA dr2 he hA hpA (hAB.symm ▸ hqB)
    omega
  have hx := h.earlier.bad_component_cost ha hs (by omega) hA hpA mp np
  have hy := h.earlier.bad_component_cost ha hs (by omega) hB hqB mq nq
  have hb := h.earlier.components_budget ha hs (by omega) hA hB hAB
  omega

theorem no_edge [Infinite α] (he : ({r,p,q} : Finset α) ∈ H)
    (dr : deg H r ≤ 2) (dp : deg H p ≤ 2)
    (ip : Incomp H r p) (iq : Incomp H r q) (ipq : Incomp H p q) : False := by
  have he' : ({p,r,q} : Finset α) ∈ H := mem_of_perm he (fun _ => or_left_comm)
  exact h.not_double he (by simp) (by simp) (triple_ne h.allowed.inA.1 he).1
    (h.leaf_on_edge he dr ip iq) (h.leaf_on_edge he' dp ip.symm ipq)

theorem no_adj_triangle [Infinite α] (dr : deg H r ≤ 2) (dp : deg H p ≤ 2)
    (dq : deg H q ≤ 2) (ip : Incomp H r p) (iq : Incomp H r q)
    (ipq : Incomp H p q) (ap : (adjGraph H).Adj r p)
    (aq : (adjGraph H).Adj r q) (apq : (adjGraph H).Adj p q) : False := by
  obtain ⟨rp,e,he,hre,hpe⟩ := adj_iff_incident.mp ap
  obtain ⟨rq,f,hf,hrf,hqf⟩ := adj_iff_incident.mp aq
  obtain ⟨pq,g,hg,hpg,hqg⟩ := adj_iff_incident.mp apq
  have hn : ({r,p,q} : Finset α) ∉ H := fun h' => h.no_edge h' dr dp ip iq ipq
  have hreq : q ∉ e := by
    intro hqe
    apply hn
    rw [tri_eq_of_subset (h.allowed.inA.1.card3 _ he) hre hpe hqe rp rq pq]
    exact he
  have hef : e ≠ f := fun eq => hreq (eq.symm ▸ hqf)
  have heg : e ≠ g := fun eq => hreq (eq.symm ▸ hqg)
  have hfg : f ≠ g := by
    intro eq
    apply hn
    rw [tri_eq_of_subset (h.allowed.inA.1.card3 _ hf) hrf (eq.symm ▸ hpg) hqf rp rq pq]
    exact hf
  have hi := two_edges_isolated dq hf hg hqf hqg hfg hrf hpg rq.symm pq.symm
  have hc := Finset.card_pos.mpr (show (isolates H {r,p}).Nonempty from ⟨q,hi⟩)
  have hr := two_le_deg he hf hre hrf hef
  have hp := two_le_deg he hg hpe hpg heg
  have hm := h.order
  have hu := h.value
  obtain ⟨h0,h1,h2⟩ := h.earlier.pair_del h.allowed h.free (by omega)
    (mem_verts_of_mem he hre) (mem_verts_of_mem he hpe) rp ip
  have h3 := pair_loss_le h.allowed.inA rp
  omega

end TripleSetup
end PA757
