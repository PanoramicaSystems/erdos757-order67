import LinkAPI
/- Three-component link theorem, including the eight-point exception.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review
variable {F D W A B C : sys} {e f g h : link}

theorem erase_nonempty {α : Type*} [DecidableEq α] {T : Finset α} {x : α}
    (hh : T.Nonempty) (hn : T ≠ {x}) : (T.erase x).Nonempty := by
  by_contra h
  have hs : T ⊆ {x} := by
    intro z hz
    exact Finset.mem_singleton.mpr (Classical.byContradiction
      (fun hne => h ⟨z,Finset.mem_erase.mpr ⟨hne,hz⟩⟩))
  exact hn (Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_singleton]; exact hh.card_pos))

theorem vertices_of_one (ha : InA A) (h : A.card = 1) : (verts A).card = 3 := by
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp h
  have hh := ha.1.card3 e (by rw [he]; simp)
  rw [he,verts_singleton,hh]

namespace Demands
variable (s : Demands F D)
include s

omit s in
theorem sum_seen :
    ∑ A ∈ touched F D, (seen F D A).card = ∑ e ∈ D, (meetingPieces F e).card := by
  have hm : ∀ A, (seen F D A).card = ∑ e ∈ D, if A ∈ meetingPieces F e then 1 else 0 := by
    intro A
    rw [← Finset.sum_filter]
    simp [seen]
  simp_rw [hm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.sum_filter]
  have eq : (touched F D).filter (· ∈ meetingPieces F e) = meetingPieces F e := by
    ext A
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h =>
      Finset.mem_filter.mpr ⟨met_from_touch he h,h⟩⟩
  simp [eq]

theorem three_hall (h3 : (touched F D).card = 3)
    (hA : A ∈ touched F D) : ∀ W ⊆ D,
    W.card ≤ ∑ C ∈ touched F W, if C = A then (2:ℕ) else 1 := by
  classical
  let limit := fun C : sys => if C = A then (2:ℕ) else 1
  intro W hw
  change W.card ≤ ∑ C ∈ touched F W, limit C
  have hd := s.card
  by_cases h : 3 ≤ W.card
  · rw [s.see_all hw h]
    have hh : (∑ C ∈ (touched F D).erase A, (1:ℕ)) ≤
        ∑ C ∈ (touched F D).erase A, limit C := by
      apply Finset.sum_le_sum
      intro i _
      unfold limit
      split <;> omega
    have hc := Finset.card_erase_add_one hA
    have hsum := Finset.sum_erase_add (touched F D) limit hA
    have ha : limit A = 2 := by simp [limit]
    rw [Finset.sum_const,smul_eq_mul] at hh
    have := Finset.card_le_card hw
    omega
  have hh : (touched F W).card ≤ ∑ C ∈ touched F W, limit C := by
    have h' : (∑ _C ∈ touched F W, (1:ℕ)) ≤ ∑ C ∈ touched F W, limit C := by
      apply Finset.sum_le_sum
      intro i _
      unfold limit
      split <;> omega
    simpa using h'
  by_contra! hlt
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨B,hB⟩ := s.incident (hw he)
  have h0 := met_from_touch he hB
  have hpos := Finset.card_pos.mpr (show (touched F W).Nonempty from ⟨B,h0⟩)
  have eq := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0)
    (by rw [Finset.card_singleton]; omega)).symm
  have allB : ∀ f ∈ W, meetingPieces F f = {B} := by
    intro f hf
    have hsub : meetingPieces F f ⊆ {B} := by
      rw [← eq]
      exact fun _ h => met_from_touch hf h
    exact Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_singleton]; exact (s.incident (hw hf)).card_pos)
  obtain ⟨f,hf,g,hg,hne⟩ := Finset.one_lt_card.mp (show 1 < W.card by omega)
  exact s.no_two_loops h3 (hw hf) (hw hg) hne (allB _ hf) (allB _ hg)

theorem incompatible_contacts (h3 : (touched F D).card = 3) (hA : A ∈ touched F D) :
    ∃ p ∈ verts A, ∃ q ∈ verts A, p ∈ verts D ∧ q ∈ verts D ∧ Incomp A p q := by
  classical
  by_contra! all
  let limit := fun C : sys => if C = A then (2:ℕ) else 1
  obtain ⟨w,card,inside,hit,_⟩ := hall_capacity (meetingPieces F) limit (s.three_hall h3 hA)
  apply s.bad
  apply canMeet_of_piece_meet s.adm.ha w _ hit
  intro C hc
  have h := card C
  rcases (w C).eq_empty_or_nonempty with he|he
  · obtain ⟨T,hT,_⟩ := exists_tauSet (s.adm.sub (isClosedIn_of_mem_comps hc).1).ha.edges_nonempty
    exact ⟨T,hT,by intro i hi; simp [he] at hi⟩
  by_cases h0 : (w C).card = 1
  · obtain ⟨e,heq⟩ := Finset.card_eq_one.mp h0
    obtain ⟨he,hm⟩ := inside C e (by rw [heq]; simp)
    rw [heq]
    exact s.one he hm
  have hne := he.card_pos
  unfold limit at h
  split at h
  · rename_i hCA; subst C
    obtain ⟨e,f,_,heq⟩ := Finset.card_eq_two.mp (show (w A).card = 2 by omega)
    obtain ⟨he,hm⟩ := inside A e (by rw [heq]; simp)
    obtain ⟨hf,hn⟩ := inside A f (by rw [heq]; simp)
    obtain ⟨p,hp,hp'⟩ := met_point hm
    obtain ⟨q,hq,hq'⟩ := met_point hn
    rw [heq]
    exact pair_meet hp hq (all p hp' q hq' (mem_verts_of_mem he hp) (mem_verts_of_mem hf hq))
  · omega

theorem three_incompatible (h3 : (touched F D).card = 3)
    (hA : A ∈ touched F D) : ∃ p ∈ verts A, ∃ q ∈ verts A, Incomp A p q := by
  obtain ⟨p,hp,q,hq,_,_,hi⟩ := s.incompatible_contacts h3 hA
  exact ⟨p,hp,q,hq,hi⟩

theorem no_loops (ht : Tools F D) (h3 : (touched F D).card = 3)
    (he : e ∈ D) (ha : meetingPieces F e = {A}) : False := by
  have hA := met_from_touch he (show A ∈ meetingPieces F e by rw [ha]; simp)
  obtain ⟨f,hf,haf,hne⟩ := s.second hA e
  let W : sys := {e,f}
  have hw : W ⊆ D := Finset.insert_subset_iff.mpr ⟨he,Finset.singleton_subset_iff.mpr hf⟩
  apply s.solve_last_two hA hw (Finset.card_pair hne.symm) (s.solve_loop (ht _ hA) he ha haf)
  · intro g hg
    obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp hg
    apply erase_nonempty (s.incident hg)
    intro h
    exact s.no_two_loops h3 he hg (fun eq => hn (eq ▸ Finset.mem_insert_self _ _)) ha h
  · have sub : (touched F D).erase A ⊆ (touched F (D \ W)).erase A := by
      intro B hB
      obtain ⟨hba,hB⟩ := Finset.mem_erase.mp hB
      obtain ⟨g,hg,hbg,hgf⟩ := s.second hB f
      have hge : g ≠ e := by
        intro h; subst g
        exact hba (Finset.mem_singleton.mp (ha ▸ hbg))
      have hgw : g ∉ W := by simp [W,hge,hgf]
      exact Finset.mem_erase.mpr ⟨hba,met_from_touch (Finset.mem_sdiff.mpr ⟨hg,hgw⟩) hbg⟩
    have hc := Finset.card_erase_add_one hA
    exact le_trans (by omega) (Finset.card_le_card sub)

theorem cross_count (ht : Tools F D) (h3 : (touched F D).card = 3) (he : e ∈ D) :
    (meetingPieces F e).card = 2 := by
  have hp := (s.incident he).card_pos
  have hu := s.at_most_two he
  by_contra h
  obtain ⟨A,hA⟩ := Finset.card_eq_one.mp (show (meetingPieces F e).card = 1 by omega)
  exact s.no_loops ht h3 he hA

theorem three_last (ht : Tools F D) (h3 : (touched F D).card = 3)
    (hA : A ∈ touched F D) (hw : W ⊆ D) (hw2 : W.card = 2)
    (h : (touched F D).erase A ⊆ touched F (D \ W)) : ¬ CanMeet A W := by
  intro hh
  apply s.solve_last_two hA hw hw2 hh
  · intro e he
    have he' := (Finset.mem_sdiff.mp he).1
    exact erase_nonempty (s.incident he') (fun eq => s.no_loops ht h3 he' eq)
  · have sub : (touched F D).erase A ⊆ (touched F (D \ W)).erase A :=
      fun _ hh => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hh).1,h hh⟩
    have hc := Finset.card_erase_add_one hA
    exact le_trans (by omega) (Finset.card_le_card sub)

theorem misses (ht : Tools F D) (h3 : (touched F D).card = 3)
    (hA : A ∈ touched F D) : ∃ e ∈ D, A ∉ meetingPieces F e := by
  by_contra! hall
  have h4 : (seen F D A).card = 4 := by
    have eq : seen F D A = D := Finset.Subset.antisymm seen_sub
      (fun e he => seen_iff.mpr ⟨he,hall e he⟩)
    rw [eq,s.card]
  have ha := s.seen_le A
  have aa := s.adm.sub (port_sub hA)
  have hm : 1 < A.card := by
    have hp := (nonempty_of_mem_comps (touch_sub hA)).card_pos
    by_contra! h
    have := vertices_of_one aa.ha (by omega)
    omega
  obtain ⟨B,C,hbc,hba,hca,heq⟩ := parts_two hA h3
  have hB : B ∈ touched F D := by rw [heq]; simp
  have hC : C ∈ touched F D := by rw [heq]; simp
  have no : ∀ e ∈ seen F D B, ∀ f ∈ seen F D C, e ≠ f := by
    intro e he f hf eq
    subst f
    have he' := seen_sub he
    exact third_excluded (seen_iff.mp he).2 (seen_iff.mp hf).2 (hall e he')
      hbc hba hca (s.at_most_two he')
  have bad : ∀ e ∈ seen F D B, ∀ f ∈ seen F D C, ¬ CanMeet A {e,f} := by
    intro e he f hf
    apply s.three_last ht h3 hA
      (Finset.insert_subset_iff.mpr ⟨seen_sub he,Finset.singleton_subset_iff.mpr (seen_sub hf)⟩)
      (Finset.card_pair (no e he f hf))
    intro U hU
    have hu : U = B ∨ U = C := by
      rw [heq] at hU
      simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at hU
      tauto
    rcases hu with rfl|rfl
    · obtain ⟨g,hg,hg',hne⟩ := s.second hB e
      have hgf := no g (seen_iff.mpr ⟨hg,hg'⟩) f hf
      exact met_from_touch (Finset.mem_sdiff.mpr ⟨hg,by simp [hne,hgf]⟩) hg'
    · obtain ⟨g,hg,hg',hne⟩ := s.second hC f
      have hge := (no e he g (seen_iff.mpr ⟨hg,hg'⟩)).symm
      exact met_from_touch (Finset.mem_sdiff.mpr ⟨hg,by simp [hne,hge]⟩) hg'
  obtain ⟨e,he,h,hh,eh⟩ := Finset.one_lt_card.mp (s.min_seen hB)
  obtain ⟨f,hf,g,hg,fg⟩ := Finset.one_lt_card.mp (s.min_seen hC)
  exact s.no_chain (ht A hA) hA hm (seen_sub he) (seen_sub hf) (seen_sub hg) (seen_sub hh)
    (hall e (seen_sub he)) (hall f (seen_sub hf)) (hall g (seen_sub hg))
    (hall h (seen_sub hh)) fg eh (bad e he f hf) (bad e he g hg)
    (by rw [Finset.pair_comm]; exact bad h hh f hf)

theorem three_bad (ht : Tools F D) (h3 : (touched F D).card = 3)
    (hA : A ∈ touched F D) (he : e ∈ seen F D A) (hf : f ∈ seen F D A)
    (hn : e ≠ f) : ¬ CanMeet A {e,f} := by
  obtain ⟨g,hg,hga⟩ := s.misses ht h3 hA
  have hge : g ≠ e := fun h => hga (h.symm ▸ (seen_iff.mp he).2)
  have hgf : g ≠ f := fun h => hga (h.symm ▸ (seen_iff.mp hf).2)
  have sub : meetingPieces F g ⊆ (touched F D).erase A := by
    intro C hc
    exact Finset.mem_erase.mpr ⟨fun h => hga (h ▸ hc),met_from_touch hg hc⟩
  have hc := Finset.card_erase_add_one hA
  have hg' := s.cross_count ht h3 hg
  have heq := Finset.eq_of_subset_of_card_le sub (by omega)
  apply s.three_last ht h3 hA
    (Finset.insert_subset_iff.mpr ⟨seen_sub he,Finset.singleton_subset_iff.mpr (seen_sub hf)⟩)
    (Finset.card_pair hn)
  rw [← heq]
  exact fun C hC => met_from_touch (Finset.mem_sdiff.mpr ⟨hg,by simp [hge,hgf]⟩) hC

theorem three_degrees (ht : Tools F D) (h3 : (touched F D).card = 3)
    (hA : A ∈ touched F D) :
    (seen F D A).card = 2 ∨ ((seen F D A).card = 3 ∧ A.card = 1) := by
  obtain ⟨e,he,h⟩ := s.misses ht h3 hA
  have low := s.min_seen hA
  have hle : (seen F D A).card < D.card :=
    Finset.card_lt_card (Finset.ssubset_iff_of_subset seen_sub |>.mpr
      ⟨e,he,fun hh => h (seen_iff.mp hh).2⟩)
  have hd := s.card
  by_cases h2 : (seen F D A).card = 2
  · exact Or.inl h2
  have h3' : (seen F D A).card = 3 := by omega
  refine Or.inr ⟨h3',?_⟩
  have pos := (nonempty_of_mem_comps (touch_sub hA)).card_pos
  by_contra hn
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0 < (seen F D A).card by omega)
  obtain ⟨p,q,hpq,hpg,hqg,heq⟩ := parts_two hg h3'
  have hp : p ∈ seen F D A := by rw [heq]; simp
  have hq : q ∈ seen F D A := by rw [heq]; simp
  exact s.no_chain (ht A hA) hA (by omega) (seen_sub hp) (seen_sub hq) (seen_sub hg)
    (seen_sub hg) (seen_iff.mp hp).2 (seen_iff.mp hq).2 (seen_iff.mp hg).2
    (seen_iff.mp hg).2 hqg hpg (s.three_bad ht h3 hA hp hq hpq)
    (s.three_bad ht h3 hA hp hg hpg) (s.three_bad ht h3 hA hq hg hqg)

theorem three_total (ht : Tools F D) (h3 : (touched F D).card = 3) :
    ∑ A ∈ touched F D, (seen F D A).card = 8 := by
  rw [sum_seen,Finset.sum_congr rfl (show ∀ e ∈ D, (meetingPieces F e).card = 2 from fun _ h => s.cross_count ht h3 h), Finset.sum_const,s.card]
  decide

end Demands
#print axioms Demands.three_incompatible
#print axioms Demands.three_degrees
#print axioms Demands.three_total
end PA757.Review
