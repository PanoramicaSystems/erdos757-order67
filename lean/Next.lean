import Eight
/- Removing the exceptional positive order eight in one restoration.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 Erdos757EightFifteenths
namespace PA757.Review
variable {H F P D C : sys} {I : Finset ℝ} {x : ℝ}

theorem pair_at {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hx : x ∈ S) (h : S.card = 2) : ∃ y, x ≠ y ∧ S = {x,y} := by
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨_,ne,rfl⟩
  · exact ⟨_,ne.symm,Finset.pair_comm _ _⟩

theorem Raised.eight_next (k : Raised H F D x) (sm : SmallInput)
    (c : Connected H) (dx : deg H x = 4) (eq : touched F D = comps F)
    (hp : P ∈ comps F) (bp : slack P = 1) (n : (verts P).card = 8)
    (ht : ∀ A ∈ comps F, A ≠ P → slack A = 0 ∧ TightData A) :
    WeightBound H ∧ (verts H).card ≠ 8 := by
  have hv := sum_card_verts_comps k.s.adm.ha.edges_nonempty
  have hm := sum_card_comps k.s.adm.ha.edges_nonempty
  have hl := k.count_kept dx
  have hn := k.order
  have hme := k.count
  have sub := (isClosedIn_of_mem_comps hp).1
  have a := k.s.adm.sub sub
  have cc := connected_component k.s.adm.ha hp
  have lp := kept_eight a cc bp n (sub.trans k.sub)
  have mp := eight_edges a cc bp n
  have hsize := k.s.size_le
  rw [eq] at hsize
  by_cases h3 : (comps F).card = 3
  · have h3' := eq.symm ▸ h3
    obtain ⟨A,B,ab,ap,bp',hab⟩ := parts_two hp h3
    have ha : A ∈ comps F := by rw [hab]; simp
    have hb : B ∈ comps F := by rw [hab]; simp
    have la := k.three_kept sm (eq.symm ▸ ha) (ht A ha ap).1 (ht A ha ap).2 h3'
    have lb := k.three_kept sm (eq.symm ▸ hb) (ht B hb bp').1 (ht B hb bp').2 h3'
    rw [hab,sum_tri _ ab ap bp'] at hv hm hl
    unfold WeightBound Num.w
    exact ⟨⟨by omega,by intro q he; omega⟩,by omega⟩
  by_cases h2 : (comps F).card = 2
  · obtain ⟨A,ne,hA⟩ := pair_at hp h2
    have ha : A ∈ comps F := by rw [hA]; simp
    obtain ⟨ba,ta⟩ := ht A ha ne.symm
    obtain ⟨la,la'⟩ := k.tight_kept sm (eq.symm ▸ ha) ba ta
    rw [hA,Finset.sum_pair ne] at hv hm hl
    have row := ta.1
    unfold Num.tightRows at row
    unfold WeightBound Num.w
    exact ⟨⟨by omega,by intro q he; omega⟩,by omega⟩
  have pos := Finset.card_pos.mpr (show (comps F).Nonempty from ⟨_,hp⟩)
  have h1 : comps F = {P} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hp)
    (by rw [Finset.card_singleton]; omega)).symm
  rw [h1,Finset.sum_singleton] at hv hm
  have := sparse_count k.adm.ha k.adm.hs c.1
  exfalso
  omega

theorem Stage.after_eight (d : Stage H I P) (sm : SmallInput) (tr : TightThrough 67)
    (n : (verts P).card = 8) : ∃ J Q, Stage H J Q ∧ (verts Q).card ≠ 8 := by
  have hI : I.Nonempty := by
    by_contra! h
    have hP := d.hp
    rw [h] at hP
    have he : del H ∅ = H := by simp [del]
    rw [he,comps_eq_singleton d.c d.a.ha,Finset.mem_singleton] at hP
    rw [hP,d.n] at n
    contradiction
  obtain ⟨x,hx⟩ := hI
  let S : Finset ℝ := {x}
  let Q := zone H I P S
  have hs : S ⊆ I := Finset.singleton_subset_iff.mpr hx
  have dx : deg Q x = 4 := (d.zone_high hs).1 x (by simp [S])
  have b : slack Q = 1 := (d.zone_numbers hs).1
  have k := raised (d.zone_adm hs) b.le dx
  have eq := Finset.Subset.antisymm (touch_sub (D:=linkDemands Q (del Q {x})))
    (connected_meeting_links (d.zone_conn hs) (del_strict (mem_verts_of_deg_pos (by omega))))
  have ce : comps (del Q {x}) = pieces H I P S := d.zone_comps hs
  have hp : P ∈ comps (del Q {x}) := by rw [ce]; exact Finset.mem_insert_self _ _
  have ht : ∀ A ∈ comps (del Q {x}), A ≠ P → slack A = 0 ∧ TightData A := by
    intro A hA ne
    have ha := d.piece_sub (ce ▸ hA)
    exact ⟨d.tight ha ne,d.data tr ha ne⟩
  obtain ⟨hw,ne⟩ := k.eight_next sm (d.zone_conn hs) dx eq hp d.bp n ht
  refine ⟨I \ S,Q,⟨d.a,d.c,d.b,d.n,d.m,d.hi.sub Finset.sdiff_subset,d.zone_mem hs,b,hw,?_⟩,ne⟩
  intro y hy
  obtain ⟨e,he,hye,hn⟩ := d.near y (Finset.mem_sdiff.mp hy).1
  exact ⟨e,he,hye,fun h => hn (h.mono_right (verts_mono zone_start))⟩

theorem ready_stage (hp : SubcubicInput) (sm : SmallInput) (tr : TightThrough 67)
    {U : Finset ℝ} (h : Critical67 U) :
    ∃ I P, Stage (apEdges U) I P ∧ (verts P).card ≠ 8 := by
  obtain ⟨I,P,d⟩ := into_stage hp h
  by_cases n : (verts P).card = 8
  · exact d.after_eight sm tr n
  exact ⟨I,P,d,n⟩

#check @ready_stage
#print axioms ready_stage
end PA757.Review
