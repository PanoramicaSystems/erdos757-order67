import Cross4
/- The two touched components. Only two or three crossings survive.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review
variable {F D A B : sys} {e f g h : link}

structure TwoCross (F D A B : sys) (e f g h : link) : Prop where
  m : Quad D e f g h
  loop1 : meetingPieces F e = {A}
  loop2 : meetingPieces F f = {A}
  ag : A ∈ meetingPieces F g
  ah : A ∈ meetingPieces F h
  bg : B ∈ meetingPieces F g
  bh : B ∈ meetingPieces F h
  badB : ¬ CanMeet B {g,h}
  no1 : ¬ CanMeet A {e,f,g}
  no2 : ¬ CanMeet A {e,f,h}

structure ThreeCross (F D A B : sys) (e f g h : link) : Prop where
  m : Quad D e f g h
  loop1 : meetingPieces F e = {A}
  af : A ∈ meetingPieces F f
  ag : A ∈ meetingPieces F g
  ah : A ∈ meetingPieces F h
  bf : B ∈ meetingPieces F f
  bg : B ∈ meetingPieces F g
  bh : B ∈ meetingPieces F h
  single : B.card = 1
  no1 : ¬ CanMeet A {e,f,g}
  no2 : ¬ CanMeet A {e,f,h}
  no3 : ¬ CanMeet A {e,g,h}

def Duo (F D A B : sys) : Prop :=
  ∃ e f g h, TwoCross F D A B e f g h ∨ ThreeCross F D A B e f g h

namespace Demands
variable (s : Demands F D)
include s

theorem either (hab : touched F D = {A,B}) (he : e ∈ D) :
    A ∈ meetingPieces F e ∨ B ∈ meetingPieces F e := by
  obtain ⟨C,hC⟩ := s.incident he
  have h := met_from_touch he hC
  rw [hab] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl
  · exact Or.inl hC
  · exact Or.inr hC

theorem only (hab : touched F D = {A,B}) (he : e ∈ D) (hn : B ∉ meetingPieces F e) :
    meetingPieces F e = {A} := by
  refine Finset.Subset.antisymm ?_
    (Finset.singleton_subset_iff.mpr ((s.either hab he).resolve_right hn))
  intro C hC
  have h := met_from_touch he hC
  rw [hab] at h
  exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp h).resolve_right
    (fun h => hn (Finset.mem_singleton.mp h ▸ hC)))

theorem full_side (ht : Tools F D) (hab : touched F D = {A,B}) (hne : A ≠ B) :
    FullContact F D A ∨ FullContact F D B := by
  by_contra no
  have ha : ¬ FullContact F D A := fun h => no (Or.inl h)
  have hb : ¬ FullContact F D B := fun h => no (Or.inr h)
  unfold FullContact at ha hb
  push Not at ha hb
  obtain ⟨e,he,hbe⟩ := hb
  obtain ⟨f,hf,haf⟩ := ha
  have ha := (s.either hab he).resolve_right hbe
  have hb := (s.either hab hf).resolve_left haf
  have hA := met_from_touch he ha
  have hB := met_from_touch hf hb
  have ea := s.only hab he hbe
  have fb := s.only (hab.trans (Finset.pair_comm _ _)) hf haf
  have ef : e ≠ f := fun eq => haf (eq ▸ ha)
  obtain ⟨g,h,m⟩ := s.four_list he hf ef
  obtain ⟨_,_,hg,hh⟩ := m.mem
  have ag : A ∈ meetingPieces F g ∨ A ∈ meetingPieces F h := by
    obtain ⟨z,hz,az,nz⟩ := s.second hA e
    rw [m.eq] at hz
    have nf : z ≠ f := fun h => haf (h ▸ az)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with h|h|rfl|rfl
    · contradiction
    · contradiction
    · exact Or.inl az
    · exact Or.inr az
  have bg : B ∈ meetingPieces F g ∨ B ∈ meetingPieces F h := by
    obtain ⟨z,hz,bz,nz⟩ := s.second hB f
    rw [m.eq] at hz
    have ne : z ≠ e := fun h => hbe (h ▸ bz)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with h|h|rfl|rfl
    · contradiction
    · contradiction
    · exact Or.inl bz
    · exact Or.inr bz
  have g' := s.either hab hg
  have h' := s.either hab hh
  have choice : (A ∈ meetingPieces F g ∧ B ∈ meetingPieces F h) ∨
      (A ∈ meetingPieces F h ∧ B ∈ meetingPieces F g) := by
    by_cases a : A ∈ meetingPieces F g
    · by_cases b : B ∈ meetingPieces F h
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr ⟨h'.resolve_right b,bg.resolve_right b⟩
    · exact Or.inr ⟨ag.resolve_left a,g'.resolve_left a⟩
  rcases choice with h|h
  · exact s.no_double hA hB hne m.swap23
      (s.solve_loop (ht A hA) he ea h.1) (s.solve_loop (ht B hB) hf fb h.2)
  · exact s.no_double hA hB hne m.swap34.swap23
      (s.solve_loop (ht A hA) he ea h.1) (s.solve_loop (ht B hB) hf fb h.2)

theorem tight_one (ha : A ∈ touched F D) (hb : B ∈ touched F D) (hne : A ≠ B) :
    slack A = 0 ∨ slack B = 0 := by
  have a := component_nonneg s.adm (touch_sub ha)
  have b := component_nonneg s.adm (touch_sub hb)
  have sub : ({A,B} : Finset sys) ⊆ comps F :=
    Finset.insert_subset_iff.mpr ⟨touch_sub ha, Finset.singleton_subset_iff.mpr (touch_sub hb)⟩
  have hh := Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ h _ => component_nonneg s.adm h)
  rw [Finset.sum_pair hne,add_slack s.adm.ha] at hh
  have := s.small
  omega

theorem no_three (hA : A ∈ touched F D) (hB : B ∈ touched F D) (hne : A ≠ B)
    (m : Quad D e f g h) (bh : B ∈ meetingPieces F h) :
    ¬ CanMeet A {e,f,g} := by
  intro hu
  exact s.bad (demand_mono (two_choices s.adm.ha (touch_sub hA) (touch_sub hB)
    hne hu (s.one m.mem.2.2.2 bh)) m.split)

theorem classify_full (ht : Tools F D) (hab : touched F D = {A,B}) (hne : A ≠ B)
    (ha : FullContact F D A) : Duo F D A B := by
  have hA := s.full_hit ha
  have hB : B ∈ touched F D := by rw [hab]; simp
  have hn : ¬ FullContact F D B := by
    intro hb
    rcases s.tight_one hA hB hne with sl|sl
    · exact s.all_cross ht hb ha hne.symm sl
    · exact s.all_cross ht ha hb hne sl
  unfold FullContact at hn
  push Not at hn
  obtain ⟨e,he,hbe⟩ := hn
  have ea := s.only hab he hbe
  obtain ⟨g,hg,h,hH,gh⟩ := Finset.one_lt_card.mp (s.min_seen hB)
  obtain ⟨hg,bg⟩ := seen_iff.mp hg
  obtain ⟨hh,bh⟩ := seen_iff.mp hH
  have eg : e ≠ g := fun h => hbe (h.symm ▸ bg)
  have eh : e ≠ h := fun h => hbe (h.symm ▸ bh)
  have three : ({e,g,h} : sys).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [eg,eh]), Finset.card_pair gh]
  have fst : ({e,g,h} : sys) ⊆ D := by simp [Finset.insert_subset_iff,he,hg,hh]
  have hhD := Finset.card_sdiff_add_card_eq_card fst
  have d := s.card
  obtain ⟨f,eq⟩ := Finset.card_eq_one.mp (show (D \ {e,g,h}).card = 1 by omega)
  have h' : f ∈ D \ {e,g,h} := by rw [eq]; simp
  obtain ⟨hf,nf⟩ := Finset.mem_sdiff.mp h'
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nf
  have m : Quad D e f g h := by
    refine ⟨?_,Ne.symm nf.1,eg,eh,nf.2.1,nf.2.2,gh⟩
    have union := Finset.sdiff_union_of_subset fst
    rw [eq] at union
    exact union.symm.trans (by ext i; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto)
  have no1 := s.no_three hA hB hne m bh
  have no2 := s.no_three hA hB hne m.swap34 bg
  have bad := s.no_double hA hB hne m (s.solve_loop (ht A hA) he ea (ha f hf))
  refine ⟨e,f,g,h,?_⟩
  by_cases bf : B ∈ meetingPieces F f
  · have bad' := s.no_double hA hB hne m.swap23 (s.solve_loop (ht A hA) he ea (ha g hg))
    have bad'' := s.no_double hA hB hne m.swap34.swap23 (s.solve_loop (ht A hA) he ea (ha h hh))
    have hpos := (nonempty_of_mem_comps (touch_sub hB)).card_pos
    have sing : B.card = 1 := by
      by_contra hn
      exact s.no_chain (ht B hB) hB (by omega) hf hg hh hh bf bg bh bh gh m.fh
        bad'' bad' bad
    exact Or.inr ⟨m,ea,ha f hf,ha g hg,ha h hh,bf,bg,bh,sing,no1,no2,
      s.no_three hA hB hne m.swap23.swap34 bf⟩
  · exact Or.inl ⟨m,ea,s.only hab hf bf,ha g hg,ha h hh,bg,bh,bad,no1,no2⟩

theorem two_classification (ht : Tools F D) (hab : touched F D = {A,B}) (hne : A ≠ B) :
    Duo F D A B ∨ Duo F D B A := by
  rcases s.full_side ht hab hne with ha|hb
  · exact Or.inl (s.classify_full ht hab hne ha)
  · exact Or.inr (s.classify_full ht (hab.trans (Finset.pair_comm _ _)) hne.symm hb)

end Demands
#check @Demands.two_classification
#print axioms Demands.two_classification
end PA757.Review
