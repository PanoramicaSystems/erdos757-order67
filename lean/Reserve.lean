import Bounds
/- A Hall obstruction can be chosen to be an actual obstruction, even
   when the capacities underestimate what a piece can meet.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi

variable {F D W A B C : sys} {b : ℝ → ℕ} {e f : link} {x y : ℝ}

def Works (F D : sys) := ∃ a : sys → sys, (∀ C ∈ comps F, CanMeet C (a C)) ∧
    ∀ e ∈ D, ∃ C ∈ meetingPieces F e, e ∈ a C

theorem Works.meet (w : Works F D) (a : InA F) : CanMeet F D := by
  obtain ⟨d,loc,hit⟩ := w
  exact canMeet_of_piece_meet a d loc hit

theorem empty_meet (a : InA C) : CanMeet C ∅ := by
  obtain ⟨T,ht,_⟩ := exists_tauSet a.edges_nonempty
  exact ⟨T,ht,by simp [IsTransversal]⟩

theorem Works.single (a : InA F) (hh : ∀ e ∈ D, C ∈ meetingPieces F e)
    (h : CanMeet C D) : Works F D := by
  refine ⟨fun B => if B = C then D else ∅,?_,fun e he => ⟨C,hh e he,by simpa using he⟩⟩
  intro B hb
  dsimp only
  split
  next eq => subst B; exact h
  next => exact empty_meet (a.mono (isClosedIn_of_mem_comps hb).1)

def Permits (F D : sys) (v : sys → ℕ) := ∀ C ∈ comps F, ∀ X ⊆ D,
    (∀ e ∈ X, C ∈ meetingPieces F e) → X.card ≤ v C → CanMeet C X

def Short (F W : sys) (v : sys → ℕ) := (∑ C ∈ touched F W, v C) < W.card

theorem via_hall {v : sys → ℕ} (local_ok : Permits F D v)
    (hall : ∀ X ⊆ D, X.card ≤ ∑ C ∈ touched F X, v C) : Works F D := by
  obtain ⟨a,card,inside,hit,_⟩ := hall_capacity (meetingPieces F) v hall
  exact ⟨a,fun C hc => local_ok C hc (a C) (fun e he => (inside C e he).1)
    (fun e he => (inside C e he).2) (card C),hit⟩

theorem reserve_all {v : sys → ℕ} (local_ok : Permits F D v) (sub : W ⊆ D)
    (lo : Short F W v) (ok : Works F W)
    (maximal : ∀ U ⊆ D, Short F U v → U.card ≤ W.card) : Works F D := by
  classical
  let R := touched F W
  let options := fun e => meetingPieces F e \ R
  have hall : ∀ U ⊆ D \ W, U.card ≤ ∑ C ∈ U.biUnion options, v C := by
    intro U hu
    rcases U.eq_empty_or_nonempty with he|he
    · simp [he]
    have dis : Disjoint W U := Finset.disjoint_right.mpr fun _ h =>
      (Finset.mem_sdiff.mp (hu h)).2
    have sb := Finset.union_subset sub (hu.trans Finset.sdiff_subset)
    have big : (W ∪ U).card ≤ ∑ C ∈ touched F (W ∪ U), v C := by
      by_contra! h
      have hm := maximal _ sb h
      rw [Finset.card_union_of_disjoint dis] at hm
      have := he.card_pos
      omega
    have covers : touched F (W ∪ U) ⊆ R ∪ U.biUnion options := by
      intro C hc
      obtain ⟨e,he,hC⟩ := touch_iff.mp hc
      by_cases h : C ∈ R
      · exact Finset.mem_union_left _ h
      have ue := (Finset.mem_union.mp he).resolve_left (fun hw => h (met_from_touch hw hC))
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,ue,Finset.mem_sdiff.mpr ⟨hC,h⟩⟩)
    have dr : Disjoint R (U.biUnion options) := by
      apply Finset.disjoint_left.mpr
      intro C hc hu
      obtain ⟨e,_,h⟩ := Finset.mem_biUnion.mp hu
      exact (Finset.mem_sdiff.mp h).2 hc
    have h := big.trans (Finset.sum_le_sum_of_subset covers)
    rw [Finset.card_union_of_disjoint dis,Finset.sum_union dr] at h
    change (∑ C ∈ R, v C) < W.card at lo
    omega
  obtain ⟨g,card,inside,hit,_⟩ := hall_capacity options v hall
  obtain ⟨f,loc,found⟩ := ok
  refine ⟨fun C => if C ∈ R then f C else g C,?_,?_⟩
  · intro C hc
    dsimp only
    split
    · exact loc C hc
    exact local_ok _ hc _ (fun e he => (Finset.mem_sdiff.mp (inside C e he).1).1)
      (fun e he => (Finset.mem_sdiff.mp (inside C e he).2).1) (card C)
  intro e he
  by_cases hw : e ∈ W
  · obtain ⟨C,hc,hec⟩ := found _ hw
    exact ⟨C,hc,by dsimp only; rw [ite_eq_left (show C ∈ R from met_from_touch hw hc)]; exact hec⟩
  obtain ⟨C,hc,hec⟩ := hit e (Finset.mem_sdiff.mpr ⟨he,hw⟩)
  obtain ⟨hc,hn⟩ := Finset.mem_sdiff.mp hc
  exact ⟨C,hc,by dsimp only; rw [ite_eq_right hn]; exact hec⟩

theorem short_failure {v : sys → ℕ} (local_ok : Permits F D v) (bad : ¬ Works F D) :
    ∃ W ⊆ D, Short F W v ∧ ¬ Works F W := by
  classical
  have ex : ∃ W ⊆ D, Short F W v := by
    by_contra! h
    exact bad (via_hall local_ok (fun W hw => le_of_not_gt (h W hw)))
  obtain ⟨S,hS,lo⟩ := ex
  let sets := D.powerset.filter (fun A => Short F A v)
  have hn : sets.Nonempty := ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,lo⟩⟩
  obtain ⟨W,hW,maximal⟩ := Finset.exists_max_image sets Finset.card hn
  obtain ⟨sub,h⟩ := Finset.mem_filter.mp hW
  have sb := Finset.mem_powerset.mp sub
  exact ⟨W,sb,h,fun hh => bad (reserve_all local_ok sb h hh
    (fun U hu l => maximal _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu,l⟩)))⟩

#print axioms short_failure
end PA757.Review.Psi
