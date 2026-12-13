import Base67
/- Minimal failure of four independent nonadjacent pair demands.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review

abbrev sys := System ℝ
abbrev link := Finset ℝ
variable {H F D W A B C : sys} {e f g h : link} {x p q : ℝ}

noncomputable def touched (F D : sys) := D.biUnion (meetingPieces F)
noncomputable def seen (F D C : sys) := D.filter (fun e => C ∈ meetingPieces F e)

structure Demands (F D : sys) : Prop where
  adm : Admissible F
  small : slack F ≤ 1
  card : D.card = 4
  sub : verts D ⊆ verts F
  pairs : ∀ e ∈ D, e.card = 2
  free : ∀ e ∈ D, ∀ p ∈ e, ∀ q ∈ e, ¬ (adjGraph F).Adj p q
  dis : ∀ e ∈ D, ∀ f ∈ D, e ≠ f → Disjoint e f
  proper : ∀ W ⊂ D, CanMeet F W
  bad : ¬ CanMeet F D

theorem demand_of_high (a : Admissible H) (b : slack H ≤ 1) (d : deg H x = 4) :
    Demands (del H {x}) (linkDemands H (del H {x})) := by
  obtain ⟨hc,hp,hd,hbad,hw⟩ := four_links a.ha a.hs b d
  have hh : HighSet H {x} := by simp [HighSet,d]
  have hs := (deletion a.ha a.hs b hh).2.2.2.1
  refine ⟨a.sub (del_subset H {x}),hs.trans_le b,hc,?_,fun e he => (hp e he).1,
    fun e he => (hp e he).2,hd,hw,hbad⟩
  intro z hz
  obtain ⟨e,he,hze⟩ := in_verts_iff.mp hz
  obtain ⟨f,_,rfl⟩ := linkDemands_mem.mp he
  exact (Finset.mem_inter.mp hze).2

theorem seen_iff : e ∈ seen F D C ↔ e ∈ D ∧ C ∈ meetingPieces F e := Finset.mem_filter
theorem touch_iff : C ∈ touched F D ↔ ∃ e ∈ D, C ∈ meetingPieces F e := Finset.mem_biUnion
theorem touch_sub : touched F D ⊆ comps F := meetingFamily_subset F D
theorem seen_sub : seen F D C ⊆ D := Finset.filter_subset _ _
theorem port_sub (h : C ∈ touched F D) : C ⊆ F := (isClosedIn_of_mem_comps (touch_sub h)).1
theorem meeting_of_mem (h : C ∈ comps F) (hx : x ∈ e) (hv : x ∈ verts C) :
    C ∈ meetingPieces F e := mem_meetingPieces.mpr ⟨h,x,Finset.mem_inter.mpr ⟨hx,hv⟩⟩

theorem tau_replace {T U : Finset ℝ} (a : InA F) (hc : C ∈ comps F)
    (ht : IsTauSet F T) (hu : IsTauSet C U) : IsTauSet F (U ∪ (T \ verts C)) :=
  closed_tau_combine a (isClosedIn_of_mem_comps hc) hu
    (Cycles.closed_restrict a (isClosedIn_of_mem_comps hc) ht).2

theorem two_choices {U V : sys} (a : InA F) (ha : A ∈ comps F) (hb : B ∈ comps F)
    (hne : A ≠ B) (hu : CanMeet A U) (hv : CanMeet B V) : CanMeet F (U ∪ V) := by
  obtain ⟨T,hT,_⟩ := exists_tauSet a.edges_nonempty
  obtain ⟨X,hX,hxu⟩ := hu
  obtain ⟨Y,hY,hyv⟩ := hv
  have ht := tau_replace a hb (tau_replace a ha hT hX) hY
  have sub : X ∪ Y ⊆ Y ∪ ((X ∪ (T \ verts A)) \ verts B) := by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h,
        Finset.disjoint_left.mp (disjoint_verts_of_comps ha hb hne) (minimum_support hX h)⟩)
    · exact Finset.mem_union_left _ h
  exact ⟨_,ht,isTransversal_mono sub (transversal_union hxu hyv)⟩

theorem three_choices {U V W : sys} (a : InA F) (ha : A ∈ comps F) (hb : B ∈ comps F)
    (hc : C ∈ comps F) (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (hu : CanMeet A U) (hv : CanMeet B V) (hw : CanMeet C W) :
    CanMeet F (U ∪ V ∪ W) := by
  obtain ⟨T,hT,_⟩ := exists_tauSet a.edges_nonempty
  obtain ⟨X,hX,hxu⟩ := hu
  obtain ⟨Y,hY,hyv⟩ := hv
  obtain ⟨Z,hZ,hzw⟩ := hw
  have ht := tau_replace a hc (tau_replace a hb (tau_replace a ha hT hX) hY) hZ
  have sub : X ∪ Y ∪ Z ⊆ Z ∪ ((Y ∪ ((X ∪ (T \ verts A)) \ verts B)) \ verts C) := by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · rcases Finset.mem_union.mp h with h|h
      · have hv := minimum_support hX h
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h,
            Finset.disjoint_left.mp (disjoint_verts_of_comps ha hb hab) hv⟩),
          Finset.disjoint_left.mp (disjoint_verts_of_comps ha hc hac) hv⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h,
          Finset.disjoint_left.mp (disjoint_verts_of_comps hb hc hbc) (minimum_support hY h)⟩)
    · exact Finset.mem_union_left _ h
  exact ⟨_,ht,isTransversal_mono sub (transversal_union (transversal_union hxu hyv) hzw)⟩

theorem pair_meet (hp : p ∈ e) (hq : q ∈ f) (hi : ¬ Incomp A p q) :
    CanMeet A {e,f} := by
  obtain ⟨T,hT,h⟩ := prescribe_pair_iff.mpr hi
  refine ⟨T,hT,?_⟩
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl|hg
  · exact ⟨p,Finset.mem_inter.mpr ⟨hp,h (by simp)⟩⟩
  · rw [Finset.mem_singleton.mp hg]
    exact ⟨q,Finset.mem_inter.mpr ⟨hq,h (by simp)⟩⟩

theorem demand_mono {U V : sys} (h : CanMeet A U) (hv : V ⊆ U) : CanMeet A V := by
  obtain ⟨T,hT,hw⟩ := h
  exact ⟨_,hT,fun _ he => hw _ (hv he)⟩

namespace Demands
variable (s : Demands F D)
include s

theorem incident (he : e ∈ D) : (meetingPieces F e).Nonempty :=
  meetingPieces_nonempty (Finset.card_pos.mp (by rw [s.pairs _ he]; omega))
    ((edge_subset_verts he).trans s.sub)

theorem one (_he : e ∈ D) (hc : A ∈ meetingPieces F e) : CanMeet A {e} := by
  obtain ⟨ha,p,hp⟩ := mem_meetingPieces.mp hc
  have b := (component_slack s.adm ha).trans s.small
  have a := s.adm.sub (isClosedIn_of_mem_comps ha).1
  obtain ⟨hp,hv⟩ := Finset.mem_inter.mp hp
  obtain ⟨T,hT,hp'⟩ := available a.ha a.hs (by omega) hv
  exact ⟨T,hT,fun f hf => by
    rw [Finset.mem_singleton.mp hf]; exact ⟨p,Finset.mem_inter.mpr ⟨hp,hp'⟩⟩⟩

theorem second (hC : C ∈ touched F D) (e : link) :
    ∃ f ∈ D, C ∈ meetingPieces F f ∧ f ≠ e := by
  by_contra! h
  obtain ⟨f,hf,hC'⟩ := touch_iff.mp hC
  have eq := h f hf hC'
  subst e
  have hc := touch_sub hC
  obtain ⟨T,ht,hg⟩ := s.proper _ (Finset.erase_ssubset hf)
  obtain ⟨U,hu,hf'⟩ := s.one hf hC'
  refine s.bad ⟨_,tau_replace s.adm.ha hc ht hu,?_⟩
  intro g hg'
  by_cases eq : g = f
  · exact isTransversal_mono Finset.subset_union_left hf' _ (Finset.mem_singleton.mpr eq)
  obtain ⟨x,hx⟩ := hg g (Finset.mem_erase.mpr ⟨eq,hg'⟩)
  obtain ⟨hx,hxt⟩ := Finset.mem_inter.mp hx
  refine ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxt,?_⟩)⟩⟩
  intro hv
  exact eq (h g hg' (meeting_of_mem hc hx hv))

theorem min_seen (hc : C ∈ touched F D) : 2 ≤ (seen F D C).card := by
  obtain ⟨e,he,h⟩ := touch_iff.mp hc
  obtain ⟨f,hf,h',hne⟩ := s.second hc e
  exact Finset.one_lt_card.mpr ⟨f,seen_iff.mpr ⟨hf,h'⟩,e,seen_iff.mpr ⟨he,h⟩,hne⟩

theorem see_all (hw : W ⊆ D) (h3 : 3 ≤ W.card) : touched F W = touched F D := by
  apply Finset.Subset.antisymm
  · intro C hc
    obtain ⟨e,he,h⟩ := touch_iff.mp hc
    exact touch_iff.mpr ⟨e,hw he,h⟩
  intro C hc
  have he := s.min_seen hc
  have h := Finset.card_union_add_card_inter (seen F D C) W
  have h' := (Finset.card_le_card (Finset.union_subset (seen_sub (F:=F) (C:=C)) hw)).trans s.card.le
  obtain ⟨e,he⟩ := Finset.card_pos.mp
    (show 0 < (seen F D C ∩ W).card by omega)
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp he
  exact touch_iff.mpr ⟨e,h2,(seen_iff.mp h1).2⟩

theorem at_most_two (he : e ∈ D) : (meetingPieces F e).card ≤ 2 :=
  (meeting_count_le _ _).trans (s.pairs _ he).le

theorem outside (hw : W ⊆ D) (h2 : W.card = 2)
    (hC : touched F W = {C}) (hf : f ∈ D) (hf' : f ∉ W) :
    (touched F D).erase C ⊆ meetingPieces F f := by
  intro B hB
  obtain ⟨hne,hB⟩ := Finset.mem_erase.mp hB
  have hb : seen F D B ⊆ D \ W := by
    intro e he
    obtain ⟨he,h⟩ := seen_iff.mp he
    exact Finset.mem_sdiff.mpr ⟨he,fun hew => hne (Finset.mem_singleton.mp
      (hC ▸ touch_iff.mpr ⟨e,hew,h⟩))⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hw
  have hd := s.card
  have eq := Finset.eq_of_subset_of_card_le hb (by have := s.min_seen hB; omega)
  exact (seen_iff.mp (eq.symm ▸ Finset.mem_sdiff.mpr ⟨hf,hf'⟩)).2

theorem size_le : (touched F D).card ≤ 3 := by
  by_contra! h
  apply s.bad
  apply canMeet_of_distinct_pieces s.adm.ha
  · intro C hc x hx
    have a := s.adm.sub (isClosedIn_of_mem_comps hc).1
    have b := (component_slack s.adm hc).trans s.small
    exact available a.ha a.hs (by omega) hx
  intro W hw
  change W.card ≤ (touched F W).card
  have hd := s.card
  by_cases h3 : 3 ≤ W.card
  · rw [s.see_all hw h3]
    have := Finset.card_le_card hw
    omega
  by_contra! hlt
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨C,hC⟩ := s.incident (hw he)
  have h0 : C ∈ touched F W := touch_iff.mpr ⟨e,he,hC⟩
  have p := Finset.card_pos.mpr (show (touched F W).Nonempty from ⟨_,h0⟩)
  have h2 : W.card = 2 := by omega
  have hc := Finset.card_sdiff_add_card_eq_card hw
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < (D \ W).card by omega)
  obtain ⟨hf,hf'⟩ := Finset.mem_sdiff.mp hf
  have h1 : touched F W = {C} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0) (by simp; omega)).symm
  have sub := s.outside hw h2 h1 hf hf'
  have hu := (Finset.card_le_card sub).trans (s.at_most_two hf)
  have heq := Finset.card_erase_add_one (show C ∈ touched F D from
    touch_iff.mpr ⟨e,hw he,hC⟩)
  omega
end Demands
#print axioms Demands.size_le
end PA757.Review
