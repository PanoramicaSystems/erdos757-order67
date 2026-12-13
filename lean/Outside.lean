import MidFork
/- If all but one lost edge stay off a piece it would give a single bridge.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem CutFree_second (a : InA K) (c : CutFree K) (s : T ⊆ K) (hc : C ∈ comps T)
    (he : e ∈ K \ T) (more : 2 ≤ (K \ T).card) :
    ∃ f ∈ K \ T, e ≠ f ∧ (f ∩ verts C).Nonempty := by
  by_contra! hn
  have cl := isClosedIn_of_mem_comps hc
  have sb := cl.1.trans s
  have no : e ∉ C := fun he' => (Finset.mem_sdiff.mp he).2 (cl.1 he')
  let B := (K \ C).erase e
  have bn : B.Nonempty := by
    have ha : (K \ T).erase e ⊆ B := Finset.erase_subset_erase _ (Finset.sdiff_subset_sdiff
        (Finset.Subset.refl _) cl.1)
    exact (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem he];omega)).mono ha
  have dis : Disjoint B C := Finset.disjoint_left.mpr fun f hf =>
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hf)).2
  have hv : Disjoint (verts B) (verts C) := by
    apply Finset.disjoint_left.mpr
    intro x hb hx
    obtain ⟨f,hf,hx'⟩ := in_verts_iff.mp hb
    obtain ⟨ne,k⟩ := Finset.mem_erase.mp hf
    obtain ⟨fk,fc⟩ := Finset.mem_sdiff.mp k
    have hit : (f ∩ verts C).Nonempty := ⟨x,Finset.mem_inter.mpr ⟨hx',hx⟩⟩
    by_cases ft : f ∈ T
    · exact fc (cl.2 f ft (Finset.not_disjoint_iff_nonempty_inter.mpr hit))
    have em := hn f (Finset.mem_sdiff.mpr ⟨fk,ft⟩) ne.symm
    exact hit.ne_empty em
  have em : e ∉ B ∪ C := fun h => (Finset.mem_union.mp h).elim (Finset.notMem_erase _ _) no
  refine c.no_single_bridge a bn (nonempty_of_mem_comps hc) dis hv em ?_
  unfold B
  rw [← Finset.insert_union,Finset.insert_erase (Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp he).1,no⟩),Finset.sdiff_union_of_subset sb]

theorem outside_one (a : InA K) (c : CutFree K) (s : T ⊆ K)
    (sub : W ⊆ linkDemands K T)
    (inj : (verts K \ verts T).card ≤ 2) (more : 2 ≤ (K \ T).card)
    (full : (linkDemands K T).card ≤ W.card + 1) :
    comps T ⊆ touched T W := by
  intro C hc
  have ht : ∀ e ∈ K \ T, (e ∩ verts C).Nonempty →
      C ∈ meetingPieces T (e ∩ verts T) := by
    intro e _ hh
    obtain ⟨x,hx⟩ := hh
    obtain ⟨hx,hc'⟩ := Finset.mem_inter.mp hx
    exact meeting_of_mem hc (Finset.mem_inter.mpr
      ⟨hx,verts_mono (isClosedIn_of_mem_comps hc).1 hc'⟩) hc'
  have tt : T ⊂ K := ⟨s,by intro v;rw [Finset.sdiff_eq_empty_iff_subset.mpr v,Finset.card_empty] at more;omega⟩
  obtain ⟨p,hp,hC⟩ := touch_iff.mp (connected_meeting_links c.connected tt hc)
  obtain ⟨e,he,eq⟩ := linkDemands_mem.mp hp
  obtain ⟨f,hf,ne,hit⟩ := CutFree_second a c s hc he more
  have hq : f ∩ verts T ∈ linkDemands K T := linkDemands_mem.mpr ⟨f,hf,rfl⟩
  have diff : p ≠ f ∩ verts T := fun h => ne (links_inj a inj he hf (eq.trans h))
  by_contra no
  have hp' : p ∉ W := fun h => no (met_from_touch h hC)
  have hq' : f ∩ verts T ∉ W := fun h => no (met_from_touch h (ht f hf hit))
  have big : 1 < (linkDemands K T \ W).card := Finset.one_lt_card.mpr
    ⟨p,Finset.mem_sdiff.mpr ⟨hp,hp'⟩,_,Finset.mem_sdiff.mpr ⟨hq,hq'⟩,diff⟩
  have := Finset.card_sdiff_add_card_eq_card sub
  omega


theorem intact (a : InA T) (sp : Splits T b F) (sub : touched F W ⊆ comps T)
    (full : comps T ⊆ touched T W) : F = T ∧ touched F W = comps T := by
  have eq : touched F W = comps T := by
    refine Finset.Subset.antisymm sub ?_
    intro C hc
    obtain ⟨e,he,hC⟩ := touch_iff.mp (full hc)
    obtain ⟨x,hx,hxc⟩ := met_point hC
    have hf : x ∈ verts F := by rw [sp.verts_eq];exact verts_mono (isClosedIn_of_mem_comps hc).1 hxc
    have h := met_from_touch he (meeting_of_mem (mem_comps.mpr ⟨x,hf,rfl⟩)
      hx (mem_verts_compOf hf))
    have same := (vertex_comp_unique hc hxc).symm.trans
      (vertex_comp_unique (sub h) (mem_verts_compOf hf))
    exact same.symm ▸ h
  refine ⟨Finset.Subset.antisymm sp.sub ?_,eq⟩
  intro e he
  rw [← biUnion_comps a.edges_nonempty,← eq] at he
  obtain ⟨C,hc,he⟩ := Finset.mem_biUnion.mp he
  exact (isClosedIn_of_mem_comps (touch_sub hc)).1 he

#print axioms outside_one
#print axioms intact
end PA757.Review.Psi
