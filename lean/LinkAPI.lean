import Demand
/- Incidence choices, contacts and two-demand allocations.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review
variable {F D W A B C : sys} {e f g h : link} {x y z : ℝ}

theorem parts_two {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hm : x ∈ S) (hc : S.card = 3) :
    ∃ a b, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ S = {a,b,x} := by
  have := Finset.card_erase_add_one hm
  obtain ⟨a,b,hn,heq⟩ := Finset.card_eq_two.mp (show (S.erase x).card = 2 by omega)
  have h1 : a ≠ x := (Finset.mem_erase.mp (show a ∈ S.erase x by rw [heq]; simp)).1
  have h2 : b ≠ x := (Finset.mem_erase.mp (show b ∈ S.erase x by rw [heq]; simp)).1
  refine ⟨a,b,hn,h1,h2,?_⟩
  have h := Finset.insert_erase hm
  rw [heq] at h
  rw [← h]
  ext m
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem third_excluded {α : Type*} [DecidableEq α] {a b c : α} {T : Finset α}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : T.card ≤ 2) : False := by
  have sub : ({a,b,c} : Finset α) ⊆ T := by
    simp [Finset.insert_subset_iff,ha,hb,hc]
  have := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp [hab,hac]),Finset.card_pair hbc] at this
  omega

theorem different_choices {α : Type*} [DecidableEq α] {S T : Finset α}
    (hs : S.Nonempty) (ht : T.Nonempty) (h : 2 ≤ (S ∪ T).card) :
    ∃ a ∈ S, ∃ b ∈ T, a ≠ b := by
  by_contra! bad
  obtain ⟨s,hs⟩ := hs
  obtain ⟨t,ht⟩ := ht
  have sub : S ∪ T ⊆ {s} := by
    intro x hx
    apply Finset.mem_singleton.mpr
    rcases Finset.mem_union.mp hx with hx|hx
    · exact (bad x hx t ht).trans (bad s hs t ht).symm
    · exact (bad s hs x hx).symm
  have := Finset.card_le_card sub
  rw [Finset.card_singleton] at this
  omega

theorem met_point (ha : A ∈ meetingPieces F e) : ∃ x ∈ e, x ∈ verts A := by
  obtain ⟨x,hx⟩ := (mem_meetingPieces.mp ha).2
  exact ⟨x,Finset.mem_inter.mp hx⟩

theorem touched_pair : touched F {e,f} = meetingPieces F e ∪ meetingPieces F f := by
  simp [touched]

theorem met_from_touch (h : e ∈ D) (ha : A ∈ meetingPieces F e) : A ∈ touched F D :=
  touch_iff.mpr ⟨e,h,ha⟩

theorem loop_inside (hf : e ⊆ verts F) (h : meetingPieces F e = {A}) : e ⊆ verts A := by
  intro x hx
  have hc := meeting_of_mem (mem_comps.mpr ⟨x,hf hx,rfl⟩) hx (mem_verts_compOf (hf hx))
  have hA := Finset.mem_singleton.mp (h ▸ hc)
  exact hA ▸ mem_verts_compOf (hf hx)

theorem met_eq_of_sub (hc : A ∈ comps F) (he : e.Nonempty) (hs : e ⊆ verts A) :
    meetingPieces F e = {A} := by
  obtain ⟨x,hx⟩ := he
  apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr (meeting_of_mem hc hx (hs hx)))
  intro C hC
  obtain ⟨z,hz,hz'⟩ := met_point hC
  exact Finset.mem_singleton.mpr
    ((vertex_comp_unique (meetingPieces_subset _ _ hC) hz').symm.trans
      (vertex_comp_unique hc (hs hz)))

theorem two_inc (ha : A ∈ meetingPieces F e) (hb : B ∈ meetingPieces F e)
    (hne : A ≠ B) (h2 : e.card = 2) :
    ∃ p ∈ verts A, ∃ q ∈ verts B, p ≠ q ∧ e = {p,q} := by
  obtain ⟨p,hp,hp'⟩ := met_point ha
  obtain ⟨q,hq,hq'⟩ := met_point hb
  have hn : p ≠ q := by
    intro heq
    exact Finset.disjoint_left.mp (disjoint_verts_of_comps (meetingPieces_subset _ _ ha)
      (meetingPieces_subset _ _ hb) hne) hp' (heq.symm ▸ hq')
  refine ⟨p,hp',q,hq',hn, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · simp [Finset.insert_subset_iff,hp,hq]
  · rw [Finset.card_pair hn,h2]

def Tools (F D : sys) : Prop := ∀ A ∈ touched F D, PairTool A

namespace Demands
variable (s : Demands F D)
include s

theorem seen_le (C : sys) : (seen F D C).card ≤ (verts C).card := by
  classical
  have he : ∀ e ∈ seen F D C, ∃ x ∈ e, x ∈ verts C :=
    fun _ h => met_point (seen_iff.mp h).2
  choose! f hf hg using he
  apply Finset.card_le_card_of_injOn f (fun _ h => hg _ h)
  intro e h f' h' heq
  by_contra hn
  exact Finset.disjoint_left.mp (s.dis _ (seen_sub h) _ (seen_sub h') hn)
    (hf _ h) (heq.symm ▸ hf _ h')

theorem disjoint_points (he : e ∈ D) (hf : f ∈ D) (hne : e ≠ f)
    (hx : x ∈ e) (hy : y ∈ f) : x ≠ y := by
  intro h
  exact Finset.disjoint_left.mp (s.dis _ he _ hf hne) hx (h.symm ▸ hy)

theorem solve_loop (ht : PairTool A) (he : e ∈ D) (h : meetingPieces F e = {A})
    (hf : A ∈ meetingPieces F f) : CanMeet A {e,f} := by
  have hv := loop_inside ((edge_subset_verts he).trans s.sub) h
  obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp (s.pairs _ he)
  obtain ⟨z,hz,hz'⟩ := met_point hf
  have hp : p ∈ ({p,q} : link) := by simp
  have hq : q ∈ ({p,q} : link) := by simp
  have hn : ¬ (adjGraph A).Adj p q := by
    intro h
    obtain ⟨hn,g,hg,hp',hq'⟩ := adj_iff_incident.mp h
    have hs := (isClosedIn_of_mem_comps (meetingPieces_subset _ _ hf)).1
    exact s.free _ he p hp q hq (adj_iff_incident.mpr ⟨hn,g,hs hg,hp',hq'⟩)
  by_cases h : Incomp A z p
  · have hi : ¬ Incomp A q z := fun h' =>
      ht _ hz' _ (hv hp) _ (hv hq) hpq hn h h'.symm
    exact pair_meet hq hz hi
  · exact pair_meet hp hz (fun hh => h hh.symm)

theorem no_chain (ht : PairTool A) (hA : A ∈ touched F D) (hm : 1 < A.card)
    (he : e ∈ D) (hf : f ∈ D) (hg : g ∈ D) (hh : h ∈ D)
    (ae : A ∈ meetingPieces F e) (af : A ∈ meetingPieces F f)
    (ag : A ∈ meetingPieces F g) (ah : A ∈ meetingPieces F h)
    (fg : f ≠ g) (eh : e ≠ h)
    (bad1 : ¬ CanMeet A {e,f}) (bad2 : ¬ CanMeet A {e,g})
    (bad3 : ¬ CanMeet A {f,h}) : False := by
  obtain ⟨x,hx,hx'⟩ := met_point ae
  obtain ⟨y,hy,hy'⟩ := met_point af
  obtain ⟨z,hz,hz'⟩ := met_point ag
  obtain ⟨p,hp,hp'⟩ := met_point ah
  have a := s.adm.sub (port_sub hA)
  have b := (component_slack s.adm (touch_sub hA)).trans s.small
  have c := connected_component s.adm.ha (touch_sub hA)
  have xy : Incomp A x y := Classical.byContradiction fun h => bad1 (pair_meet hx hy h)
  have xz : Incomp A x z := Classical.byContradiction fun h => bad2 (pair_meet hx hz h)
  have yp : Incomp A y p := Classical.byContradiction fun h => bad3 (pair_meet hy hp h)
  exact star_forest a c b hm ht hx' hy' hz' hp'
    (s.disjoint_points hf hg fg hy hz) (s.disjoint_points he hh eh hx hp) xy xz yp

theorem solve_last_two (hA : A ∈ touched F D) (hw : W ⊆ D) (hw2 : W.card = 2)
    (suff : CanMeet A W)
    (both : ∀ e ∈ D \ W, ((meetingPieces F e).erase A).Nonempty)
    (enough : 2 ≤ ((touched F (D \ W)).erase A).card) : False := by
  have hd := Finset.card_sdiff_add_card_eq_card hw
  have hc := s.card
  obtain ⟨g,h,hne,heq⟩ := Finset.card_eq_two.mp (show (D \ W).card = 2 by omega)
  have h1 : g ∈ D \ W := by rw [heq]; simp
  have h2 : h ∈ D \ W := by rw [heq]; simp
  rw [heq,touched_pair] at enough
  have he : ((meetingPieces F g) ∪ (meetingPieces F h)).erase A =
      (meetingPieces F g).erase A ∪ (meetingPieces F h).erase A := by
    ext Z
    simp only [Finset.mem_erase,Finset.mem_union]
    tauto
  rw [he] at enough
  obtain ⟨B,hB,C,hC,hbc⟩ := different_choices (both g h1) (both h h2) enough
  obtain ⟨hba,hB⟩ := Finset.mem_erase.mp hB
  obtain ⟨hca,hC⟩ := Finset.mem_erase.mp hC
  have meet := three_choices s.adm.ha (touch_sub hA) (meetingPieces_subset _ _ hB)
    (meetingPieces_subset _ _ hC) hba.symm hca.symm hbc suff
    (s.one (Finset.mem_sdiff.mp h1).1 hB) (s.one (Finset.mem_sdiff.mp h2).1 hC)
  apply s.bad
  apply demand_mono meet
  intro i hi
  by_cases hw' : i ∈ W
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hw')
  have h : i ∈ ({g,h} : sys) := heq ▸ Finset.mem_sdiff.mpr ⟨hi,hw'⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  simp only [Finset.mem_union, Finset.mem_singleton]
  tauto

theorem no_two_loops (h3 : (touched F D).card = 3) (he : e ∈ D) (hf : f ∈ D)
    (hne : e ≠ f) (l1 : meetingPieces F e = {A}) (l2 : meetingPieces F f = {A}) : False := by
  let W : sys := {e,f}
  have hw : W ⊆ D := Finset.insert_subset_iff.mpr ⟨he,Finset.singleton_subset_iff.mpr hf⟩
  have hw' : W.card = 2 := Finset.card_pair hne
  have ht : touched F W = {A} := by rw [touched_pair,l1,l2,Finset.union_self]
  have hA := met_from_touch he (show A ∈ meetingPieces F e by rw [l1]; simp)
  obtain ⟨T,hT,hit⟩ := s.proper _ (Finset.ssubset_iff_subset_ne.mpr
    ⟨hw,fun eq => by have := s.card; rw [eq] at hw'; omega⟩)
  have hh := Cycles.closed_restrict s.adm.ha (isClosedIn_of_mem_comps (touch_sub hA)) hT
  have ch : CanMeet A W := by
    refine ⟨_,hh.1,?_⟩
    intro g hg
    obtain ⟨x,hx⟩ := hit g hg
    obtain ⟨hx,hxt⟩ := Finset.mem_inter.mp hx
    have hv := verts_subset_meetingFamily
      ((verts_mono hw).trans s.sub)
    change verts W ⊆ (touched F W).biUnion verts at hv
    rw [ht,Finset.singleton_biUnion] at hv
    exact ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_inter.mpr ⟨hxt,hv (mem_verts_of_mem hg hx)⟩⟩⟩
  have hsize := Finset.card_erase_add_one hA
  apply s.solve_last_two hA hw hw' ch
  · intro g hg
    obtain ⟨B,hB⟩ := Finset.card_pos.mp (show 0 < ((touched F D).erase A).card by omega)
    exact ⟨B,Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hB).1,
      s.outside hw hw' ht (Finset.mem_sdiff.mp hg).1 (Finset.mem_sdiff.mp hg).2 hB⟩⟩
  · have hd := s.card
    have hc := Finset.card_sdiff_add_card_eq_card hw
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0 < (D \ W).card by omega)
    have ss : (touched F D).erase A ⊆ (touched F (D \ W)).erase A := by
      intro Z hZ
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hZ).1,touch_iff.mpr ⟨g,hg,
        s.outside hw hw' ht (Finset.mem_sdiff.mp hg).1 (Finset.mem_sdiff.mp hg).2 hZ⟩⟩
    exact le_trans (by omega) (Finset.card_le_card ss)
end Demands
#print axioms Demands.no_two_loops
end PA757.Review
