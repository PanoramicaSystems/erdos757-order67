module

public import LinkObstruction
public import LeafFacts

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
A prescription lost in one removal, and lifting it back.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C D : System α} {x z : α} {b : α → ℕ}
  {P Q O : Finset α} {M L : ℕ}

theorem surviving_mark (hv : x ∈ verts F) (hb : 0 < b x) :
    0 < remark H F b x := by
  rw [remark_apply hv]
  omega

theorem link_positive (hp : P ∈ linkDemands H F) (hx : x ∈ P) :
    0 < deg (H \ F) x ∧ x ∈ verts F := by
  obtain ⟨e,he,rfl⟩ := linkDemands_mem.mp hp
  obtain ⟨hx,hv⟩ := Finset.mem_inter.mp hx
  exact ⟨one_le_deg (mem_verts_of_mem he hx),hv⟩

theorem link_marked (b : α → ℕ) (hp : P ∈ linkDemands H F) (hx : x ∈ P) :
    0 < remark H F b x := by
  obtain ⟨h1,h2⟩ := link_positive hp hx
  rw [remark_apply h2]
  omega

theorem link_low (ha : Allowed H) (hf : F ⊆ H) (hp : P ∈ linkDemands H F)
    (hx : x ∈ P) : deg F x ≤ 2 := by
  have h1 := (link_positive hp hx).1
  have h2 := deg_split hf x
  have h3 := ha.subcubic x
  omega

theorem link_extra_marks (H : System α) (ho : O ⊆ verts F) (hbo : ∀ z ∈ O, 0 < b z) :
    UsesMarks F (remark H F b) (insert O (linkDemands H F)) := by
  constructor
  · rw [verts_insert]
    have hs := (linkDemands_marks (H := H) (F := F) b).onVerts
    exact Finset.union_subset ho hs
  intro x hx
  have h := (linkDemands_marks (H := H) (F := F) 0).count x hx
  rw [remark_apply hx] at h ⊢
  simp only [Pi.zero_apply, Nat.zero_add] at h
  unfold deg at *
  rw [Finset.filter_insert]
  split
  next hxo =>
    have h1 := hbo x hxo
    have h2 := Finset.card_insert_le O ((linkDemands H F).filter (x ∈ ·))
    omega
  next => omega

theorem no_lift_unavailable (ht : tau F = tau H) (ho : ∀ z ∈ O, ¬ Available H z) :
    ¬ CanMeet F (insert O (linkDemands H F)) := by
  rintro ⟨T,hT,hm⟩
  obtain ⟨z,hz⟩ := hm O (Finset.mem_insert_self _ _)
  obtain ⟨hzO,hzT⟩ := Finset.mem_inter.mp hz
  refine ho _ hzO ⟨T,⟨?_,hT.2.trans ht⟩,hzT⟩
  intro e he
  by_cases hf : e ∈ F
  · exact hT.1 e hf
  have hd := linkDemands_mem.mpr ⟨e,Finset.mem_sdiff.mpr ⟨he,hf⟩,rfl⟩
  obtain ⟨y,hy⟩ := hm _ (Finset.mem_insert_of_mem hd)
  obtain ⟨hy,hyT⟩ := Finset.mem_inter.mp hy
  exact ⟨y,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,hyT⟩⟩

theorem meeting_single_component (hc : C ∈ comps F) (hp : P ⊆ verts C) :
    meetingPieces F P ⊆ {C} := by
  intro B hB
  obtain ⟨hb,x,hx⟩ := mem_meetingPieces.mp hB
  obtain ⟨hx,hxb⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_singleton.mpr ((vertex_comp_unique hb hxb).symm.trans
    (vertex_comp_unique hc (hp hx)))

theorem link_component_count (hc : C ∈ comps F) (hp : P ⊆ verts C)
    (ht : comps F ⊆ ({P,Q} : System α).biUnion (meetingPieces F)) :
    ncomp F ≤ 1 + Q.card := by
  have h : comps F ⊆ ({C} : Finset (System α)) ∪ meetingPieces F Q := by
    refine Finset.Subset.trans ht ?_
    rw [Finset.biUnion_insert, Finset.singleton_biUnion]
    exact Finset.union_subset_union (meeting_single_component hc hp) (Finset.Subset.refl _)
  rw [ncomp_eq_card_comps]
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_singleton]
  exact Nat.add_le_add_left (meeting_count_le _ _) _

theorem link_outside_component (hc : C ∈ comps F) (hp : P ⊆ verts C)
    (ht : comps F ⊆ ({P,Q} : System α).biUnion (meetingPieces F))
    (hk : 2 ≤ ncomp F) : ∃ x ∈ Q, x ∉ verts C := by
  by_contra! hn
  have h : comps F ⊆ {C} := by
    refine Finset.Subset.trans ht ?_
    rw [Finset.biUnion_insert, Finset.singleton_biUnion]
    exact Finset.union_subset (meeting_single_component hc hp) (meeting_single_component hc hn)
  rw [ncomp_eq_card_comps] at hk
  have hle := Finset.card_le_card h
  rw [Finset.card_singleton] at hle
  omega

theorem card_two_other (hd : D.card = 2) (hp : P ∈ D) :
    ∃ Q ∈ D, Q ≠ P ∧ D = {P,Q} := by
  obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp
    (show (D.erase P).card = 1 by rw [Finset.card_erase_of_mem hp,hd])
  have hq : Q ∈ D.erase P := by rw [hQ]; simp
  obtain ⟨hn,hq⟩ := Finset.mem_erase.mp hq
  exact ⟨Q,hq,hn,by conv_lhs => rw [← Finset.insert_erase hp,hQ]⟩

theorem Low.prescribe_in_link_component [Infinite α] (hl : Low α M L)
    (he : Earlier α M) (ha : Allowed H) (hf : F ⊆ H) (hb : Sufficient F b)
    (hm : F.card + 2 ≤ M) (hn : F.card + 2 < L)
    (hx : Excess F b ≤ 4) (hc : C ∈ comps F)
    (hz : z ∈ verts C) (bz : 0 < b z) (dz : deg F z ≤ 2)
    (hp : P ∈ linkDemands H F) (hp2 : P.card = 2)
    (hpC : P ⊆ verts C) (hbP : ∀ x ∈ P, 0 < b x) :
    CanMeet C {{z},P} := by
  obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp hp2
  have h1 : p ∈ ({p,q} : Finset α) := by simp
  have h2 : q ∈ ({p,q} : Finset α) := by simp
  have hC := (ha.mono hf).component hc
  have hsize := Finset.card_le_card (isClosedIn_of_mem_comps hc).1
  have hav := he.components_available (ha.mono hf) hb (by omega) (by omega) _ hc _ hz
  have hu := he.component_budget (ha.mono hf) hb (by omega) hc
  apply hl.marked_prescribe_pair he hC (connected_component (ha.inA.mono hf) hc)
    (hb.component hc) (by rw [excess_restrict]; omega) (by omega) (by omega)
    hz (hpC h1) (hpC h2) (by rw [restrictMarks_apply hz]; exact bz)
    (by rw [restrictMarks_apply (hpC h1)]; exact hbP p h1)
    (by rw [restrictMarks_apply (hpC h2)]; exact hbP q h2)
    (by rw [component_deg hc hz]; exact dz)
    (by rw [component_deg hc (hpC h1)]; exact link_low ha hf hp h1)
    (by rw [component_deg hc (hpC h2)]; exact link_low ha hf hp h2)
    hav hpq
  intro hadj
  obtain ⟨hn,e,hec,hpe,hqe⟩ := adj_iff_incident.mp hadj
  exact linkDemands_nonadj ha.inA hf hp h1 h2 (adj_iff_incident.mpr
    ⟨hn,e,(isClosedIn_of_mem_comps hc).1 hec,hpe,hqe⟩)

end PA757
