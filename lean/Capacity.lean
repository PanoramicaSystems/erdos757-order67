module

public import PieceCaps

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
The three parts of the capacity lemma. Demands may include joining triples.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C D W : System α} {b : α → ℕ}
  {M L : ℕ}

/-- The size condition when one singleton is allowed among pairs or larger demands. -/
structure PairList (D : System α) : Prop where
  ne : ∀ e ∈ D, e.Nonempty
  unique : ∀ e ∈ D, ∀ f ∈ D, e.card = 1 → f.card = 1 → e = f

/-- No pair in the demand list uses adjacent points in the remaining system. -/
def FreePairs (F D : System α) : Prop :=
  ∀ e ∈ D, e.card = 2 → ∀ p ∈ e, ∀ q ∈ e, ¬ (adjGraph F).Adj p q

theorem PairList.of_pairs (h : ∀ e ∈ D, 2 ≤ e.card) : PairList D where
  ne e he := Finset.card_pos.mp (by have := h e he; omega)
  unique e he _ _ h1 _ := by have := h e he; omega

omit [DecidableEq α] in
theorem PairList.mono (h : PairList D) (hw : W ⊆ D) : PairList W where
  ne e he := h.ne e (hw he)
  unique e he f hf := h.unique e (hw he) f (hw hf)

theorem PairList.add_triples {J : System α} (h : PairList D) (ht : ∀ e ∈ J, e.card = 3) :
    PairList (D ∪ J) := by
  have he : ∀ e ∈ D ∪ J, e.card = 1 → e ∈ D := by
    intro e he h1
    rcases Finset.mem_union.mp he with hh | hh
    · exact hh
    · have := ht e hh; omega
  refine ⟨?_,fun e he' f hf' h1 h2 => h.unique e (he e he' h1) f (he f hf' h2) h1 h2⟩
  intro e hm
  rcases Finset.mem_union.mp hm with hh | hh
  · exact h.ne e hh
  · exact Finset.card_pos.mp (by rw [ht e hh]; decide)

theorem FreePairs.add_triples {J : System α} (h : FreePairs H D)
    (hf : F ⊆ H) (ht : ∀ e ∈ J, e.card = 3) : FreePairs F (D ∪ J) := by
  intro e he h2 p hp q hq hadj
  obtain ⟨hne,g,hg,hpg,hqg⟩ := adj_iff_incident.mp hadj
  rcases Finset.mem_union.mp he with hh | hh
  · exact h e hh h2 p hp q hq (adj_iff_incident.mpr ⟨hne,g,hf hg,hpg,hqg⟩)
  · have := ht e hh; omega

omit [DecidableEq α] in
theorem pair_size_lower (hs : ∀ e ∈ W, 2 ≤ e.card) :
    2 * W.card ≤ ∑ e ∈ W, e.card := by
  simpa [Nat.mul_comm] using Finset.sum_le_sum (s := W)
    (f := fun _ => (2 : ℕ)) (g := Finset.card) hs

theorem PairList.size_lower (h : PairList W) :
    2 * W.card ≤ (∑ e ∈ W, e.card) + 1 := by
  by_cases hs : ∀ e ∈ W, 2 ≤ e.card
  · exact (pair_size_lower hs).trans (Nat.le_succ _)
  push Not at hs
  obtain ⟨e,he,hle⟩ := hs
  have h1 : e.card = 1 := by have := (h.ne e he).card_pos; omega
  have hp : ∀ f ∈ W.erase e, 2 ≤ f.card := by
    intro f hf
    obtain ⟨hne,hf⟩ := Finset.mem_erase.mp hf
    have hne1 : f.card ≠ 1 := fun h2 => hne (h.unique f hf e he h2 h1)
    have := (h.ne f hf).card_pos
    omega
  have ha := pair_size_lower hp
  have hb := Finset.card_erase_add_one he
  have hc := Finset.sum_erase_add W Finset.card he
  omega

theorem small_family_hall (hv : verts W ⊆ verts F)
    (hne : ∀ e ∈ W, e.Nonempty) (hc : W.card ≤ 1) :
    W.card ≤ ∑ C ∈ W.biUnion (meetingPieces F), pieceCapacity C := by
  rcases W.eq_empty_or_nonempty with hw | hw
  · simp [hw]
  obtain ⟨e,he⟩ := hw
  obtain ⟨C,hC⟩ := meetingPieces_nonempty (hne e he)
    (Finset.Subset.trans (edge_subset_verts he) hv)
  have hC' : C ∈ W.biUnion (meetingPieces F) := Finset.mem_biUnion.mpr ⟨e,he,hC⟩
  exact hc.trans ((pieceCapacity_pos C).trans (Finset.single_le_sum
    (f := pieceCapacity) (fun _ _ => Nat.zero_le _) hC'))

theorem PieceCaps.canMeet_pairs (h : PieceCaps F b) (he : Excess F b ≤ 2)
    (hm : UsesMarks F b D) (hp : ∀ e ∈ D, 2 ≤ e.card) :
    CanMeet F D := by
  apply h.canMeet_of_hall
  intro W hw
  have hmw := hm.mono hw
  by_cases hc : W.card ≤ 1
  · exact small_family_hall hmw.onVerts (((PairList.of_pairs hp).mono hw).ne) hc
  have hsize := pair_size_lower (W := W) (fun e hh => hp e (hw hh))
  exact h.hall_of_size hmw (by omega)

theorem PieceCaps.canMeet_single_pairs (h : PieceCaps F b) (he : Excess F b ≤ 1)
    (hm : UsesMarks F b D) (hp : PairList D) :
    CanMeet F D := by
  apply h.canMeet_of_hall
  intro W hw
  have hmw := hm.mono hw
  by_cases hc : W.card ≤ 1
  · exact small_family_hall hmw.onVerts (hp.mono hw).ne hc
  have hsize := (hp.mono hw).size_lower
  exact h.hall_of_size hmw (by omega)

theorem PairList.one_pair (h : PairList W) (hc : W.card = 2)
    (hs : (∑ e ∈ W, e.card) ≤ 3) :
    ∃ z p q : α, p ≠ q ∧ W = {{z},{p,q}} := by
  obtain ⟨e,f,hne,rfl⟩ := Finset.card_eq_two.mp hc
  rw [Finset.sum_pair hne] at hs
  have he : e ∈ ({e,f} : System α) := by simp
  have hf : f ∈ ({e,f} : System α) := by simp
  have he' := (h.ne e he).card_pos
  have hf' := (h.ne f hf).card_pos
  have hu : ¬ (e.card = 1 ∧ f.card = 1) := fun hh =>
    hne (h.unique e he f hf hh.1 hh.2)
  rcases (show (e.card = 1 ∧ f.card = 2) ∨ (e.card = 2 ∧ f.card = 1) by omega) with h|h
  · obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp h.1
    obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp h.2
    exact ⟨z,p,q,hpq,rfl⟩
  · obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp h.2
    obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp h.1
    exact ⟨z,p,q,hpq,Finset.pair_comm _ _⟩

theorem canMeet_single_pair {p q z : α}
    (h : ¬ Incomp C z p ∨ ¬ Incomp C z q) :
    CanMeet C {{z},{p,q}} := by
  have h' : ∃ T, IsTauSet C T ∧ z ∈ T ∧ (p ∈ T ∨ q ∈ T) := by
    unfold Incomp at h
    push Not at h
    rcases h with ⟨T,ht,hz,hp⟩|⟨T,ht,hz,hq⟩
    · exact ⟨T,ht,hz,Or.inl hp⟩
    · exact ⟨T,ht,hz,Or.inr hq⟩
  obtain ⟨T,ht,hz,hpq⟩ := h'
  refine ⟨T,ht,fun e he => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl|rfl
  · exact ⟨z,Finset.mem_inter.mpr ⟨by simp,hz⟩⟩
  · rcases hpq with hp|hq
    · exact ⟨p,Finset.mem_inter.mpr ⟨by simp,hp⟩⟩
    · exact ⟨q,Finset.mem_inter.mpr ⟨by simp,hq⟩⟩

theorem PieceCaps.exception (h : PieceCaps F b) (he : Excess F b ≤ 2)
    (hm : UsesMarks F b W) (hp : PairList W) (hfree : FreePairs F W)
    (hlo : LowOne C M) (hmargin : C.card + 3 ≤ M)
    (hc : C ∈ comps F) (hw : W.card = 2)
    (hsole : W.biUnion (meetingPieces F) = {C}) (hone : pieceCapacity C = 1) :
    CanMeet C W := by
  have hs := hm.size_le
  rw [hsole, Finset.sum_singleton] at hs
  have hcE := (h.excess_le hc).trans he
  rw [Excess_eq, ncomp_of_mem_comps hc] at hcE
  have hcU := h.nonneg C hc
  have hcpos : U C ≠ 0 := by intro hz; simp [pieceCapacity,hz] at hone
  have hcW : (∑ e ∈ W, e.card) ≤ 3 := by omega
  have hs3 := hp.size_lower
  have hu : U C ≤ 1 := by omega
  have hv := verts_subset_meetingFamily hm.onVerts
  rw [hsole, Finset.singleton_biUnion] at hv
  obtain ⟨z,p,q,hpq,rfl⟩ := hp.one_pair hw hcW
  have hez : ({z} : Finset α) ∈ ({{z},{p,q}} : System α) := by simp
  have hep : ({p,q} : Finset α) ∈ ({{z},{p,q}} : System α) := by simp
  have hz := hv (mem_verts_of_mem hez (Finset.mem_singleton_self z))
  have hp' := hv (mem_verts_of_mem hep (Finset.mem_insert_self p _))
  have hq := hv (mem_verts_of_mem hep (by simp : q ∈ ({p,q} : Finset α)))
  have hn : ¬ (adjGraph C).Adj p q := by
    intro hadj
    obtain ⟨hne,g,hg,hpg,hqg⟩ := adj_iff_incident.mp hadj
    exact hfree _ hep (by simp [hpq]) p (by simp) q (by simp)
      (adj_iff_incident.mpr ⟨hne,g,(isClosedIn_of_mem_comps hc).1 hg,hpg,hqg⟩)
  apply canMeet_single_pair
  by_contra! hh
  exact hlo.noFork hu hmargin hz hp' hq hpq hn hh.1 hh.2

theorem PieceCaps.canMeet_free_pairs (h : PieceCaps F b) (he : Excess F b ≤ 2)
    (hm : UsesMarks F b D) (hp : PairList D) (hfree : FreePairs F D)
    (hlo : ∀ C ∈ comps F, LowOne C M)
    (hmargin : ∀ C ∈ comps F, C.card + 3 ≤ M) :
    CanMeet F D := by
  let Accept := fun C W => C ∈ comps F → CanMeet C W
  have hopt : ∀ e ∈ D, (meetingPieces F e).Nonempty := fun e he =>
    meetingPieces_nonempty (hp.ne e he) (Finset.Subset.trans (edge_subset_verts he) hm.onVerts)
  have hlocal : ∀ C, ∀ W ⊆ D, (∀ e ∈ W, C ∈ meetingPieces F e) →
      W.card ≤ pieceCapacity C → Accept C W := by
    intro C W _ ho hk hc
    exact canMeet_of_prescribe (h.prescribe C hc)
      (fun e he => (mem_meetingPieces.mp (ho e he)).2) hk
  have hbad : ∀ W ⊆ D, W.card = 2 → ∀ C, W.biUnion (meetingPieces F) = {C} →
      pieceCapacity C = 1 → Accept C W := by
    intro W hw hw2 C hsole h1 hc
    exact h.exception he (hm.mono hw) (hp.mono hw) (fun e he => hfree e (hw he))
      (hlo C hc) (hmargin C hc) hc hw2 hsole h1
  have hlarge : ∀ W ⊆ D, 3 ≤ W.card →
      W.card ≤ ∑ C ∈ W.biUnion (meetingPieces F), pieceCapacity C := by
    intro W hw hw3
    have hsize := (hp.mono hw).size_lower
    exact h.hall_of_size (hm.mono hw) (by omega)
  obtain ⟨a,hfit,hhit⟩ := hall_capacity_pair_exception (meetingPieces F)
    pieceCapacity Accept hopt pieceCapacity_pos hlocal hbad hlarge
  exact canMeet_of_piece_meet h.inA a hfit hhit

end PA757
