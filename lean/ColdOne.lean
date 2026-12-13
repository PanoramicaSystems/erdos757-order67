module

public import ColdDrop
public import ProperHall

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Exclusion of one component after the deletion of an unavailable degree-two mark.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F G C D W : System α} {b : α → ℕ}
  {x : α} {O P Q : Finset α} {M L : ℕ}

theorem CanMeet.weaken_single (h : CanMeet C {{x},P}) (hx : x ∈ Q) :
    CanMeet C {P,Q} := by
  obtain ⟨T,hT,ht⟩ := h
  refine ⟨T,hT,?_⟩
  intro e he
  rcases Finset.mem_insert.mp he with rfl|he
  · exact ht _ (by simp)
  obtain rfl := Finset.mem_singleton.mp he
  obtain ⟨w,hw⟩ := ht {x} (by simp)
  obtain ⟨hw,hwT⟩ := Finset.mem_inter.mp hw
  obtain rfl := Finset.mem_singleton.mp hw
  exact ⟨w,Finset.mem_inter.mpr ⟨hx,hwT⟩⟩

theorem pair_one_from (hw : W ⊆ insert O D) (hw2 : W.card = 2) :
    ∃ P ∈ D, ∃ Q ∈ W, W = {P,Q} := by
  obtain ⟨P,hp⟩ := Finset.card_pos.mp
    (show 0 < (W.erase O).card by
      by_cases h : O ∈ W
      · rw [Finset.card_erase_of_mem h]; omega
      rw [Finset.erase_eq_of_notMem h]; omega)
  obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hp
  obtain ⟨Q,hq,-,heq⟩ := card_two_other hw2 hp
  exact ⟨P,(Finset.mem_insert.mp (hw hp)).resolve_left hne,Q,hq,heq⟩

theorem ColdDrop.pair_size (d : ColdDrop H F b M L) (hp : P ∈ linkDemands H F) :
    P.card = 2 := by
  obtain ⟨R,S,hl,hr,hs,-⟩ := d.pair
  rw [hl] at hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl <;> assumption

theorem ColdDrop.demand_size (d : ColdDrop H F b M L) :
    ∀ e ∈ insert (anchors F b) (linkDemands H F), 2 ≤ e.card := by
  intro e he
  rcases Finset.mem_insert.mp he with rfl|h
  · exact d.many
  exact (d.pair_size h).ge

theorem link_of_split (hs : Splits F b G) (hp : P ∈ linkDemands H F) :
    P ∈ linkDemands H G := by
  obtain ⟨e,he,rfl⟩ := linkDemands_mem.mp hp
  obtain ⟨heH,hn⟩ := Finset.mem_sdiff.mp he
  exact linkDemands_mem.mpr
    ⟨e,Finset.mem_sdiff.mpr ⟨heH,fun heG => hn (hs.sub heG)⟩,by rw [hs.verts_eq]⟩

theorem ColdDrop.meet_piece_pair [Infinite α] (d : ColdDrop H F b M L)
    (hl : Low α M L) (he : Earlier α M) (hs : Splits F (remark H F b) G)
    (hE : Excess F (remark H F b) ≤ 4)
    (hw : W ⊆ insert (anchors F b) (linkDemands H F)) (hw2 : W.card = 2)
    (hC : C ∈ comps G) (hv : verts W ⊆ verts C) : CanMeet C W := by
  obtain ⟨P,hp,Q,hq,hW⟩ := pair_one_from hw hw2
  have hpW : P ∈ W := by rw [hW]; simp
  have hpC := Finset.Subset.trans (edge_subset_verts hpW) hv
  obtain ⟨x,hx⟩ := Finset.card_pos.mp
    (show 0 < Q.card by have := d.demand_size Q (hw hq); omega)
  have hxD := mem_verts_of_mem (hw hq) hx
  have hxF := d.marked.onVerts hxD
  have hxG : x ∈ verts G := hs.verts_eq.symm ▸ hxF
  have bx : 0 < remark H F b x := (one_le_deg hxD).trans (d.marked.count x hxF)
  have dx := d.degrees hxF
  have dxG := PA757.deg_mono hs.sub x
  have hm := d.size
  have hn := d.order
  have hG := Finset.card_le_card hs.sub
  rw [hW]
  apply CanMeet.weaken_single _ hx
  exact hl.prescribe_in_link_component he d.core.allowed (Finset.Subset.trans hs.sub d.sub.1)
    hs.sufficient (by omega) (by omega) (hs.excess_le.trans hE) hC
    (hv (mem_verts_of_mem hq hx)) (surviving_mark hxG bx) (by omega)
    (link_of_split hs hp) (d.pair_size hp) hpC
    (fun _ hp' => surviving_mark (verts_mono (isClosedIn_of_mem_comps hC).1 (hpC hp'))
      (link_marked b hp hp'))

theorem ColdDrop.exact_two [Infinite α] (d : ColdDrop H F b M L)
    (hl : Low α M L) (he : Earlier α M) : ncomp F = 2 := by
  have h1 := d.positive
  have h2 := d.two he
  by_contra hn
  have hk : ncomp F = 1 := by omega
  have hm := d.size
  have hL := d.order
  have hE : Excess F (remark H F b) ≤ 4 := by have := d.excess; omega
  have hc := connected_of_ncomp d.allowed.inA hk
  have hn' : ¬ CutFree F := by
    intro hfree
    have hpos := he F d.allowed hfree (by omega)
    rw [Excess_eq,d.total,hk] at hE
    omega
  obtain ⟨G,hs,hp,-⟩ := hl.capacity he d.allowed d.enough (by omega) (by omega) d.small
  exact d.bad (hs.meet_four d.allowed.inA hc (hs.joins_nonempty d.allowed.inA hc hn') hp
    hE d.marked d.demand_size (fun _ hw hw2 _ hC hv => d.meet_piece_pair hl he hs hE hw hw2 hC hv))

end PA757
