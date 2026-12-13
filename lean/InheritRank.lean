module

public import LowCorners
public import JoinOccupancy

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
A direct Hall argument for terminal inheritance. After reserving the
components of two prescribed anchors, every family of at least two
joining edges has enough capacity outside those components.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F W C : System α}
    {b : α → ℕ} {x y : α} {R : Finset (System α)} {e : Finset α}

/-- Components untouched by W stay closed in F ∪ W. At least one extra
component of F ∪ W contains a joining edge of W. -/
theorem Splits.partial_rank (hs : Splits H b F) (ha : InA H) (hc : Connected H)
    (hw : W ⊆ H \ F) (hne : W.Nonempty) :
    2 * W.card + ncomp F ≤ (W.biUnion (meetingPieces F)).card + 2 * (H \ F).card := by
  let G := F ∪ W
  let N := W.biUnion (meetingPieces F)
  have hG : G ⊆ H := Finset.union_subset hs.sub (Finset.Subset.trans hw Finset.sdiff_subset)
  have hclosed : comps F \ N ⊆ comps G := by
    intro D hD
    obtain ⟨hd,hn⟩ := Finset.mem_sdiff.mp hD
    have hcl := isClosedIn_of_mem_comps hd
    apply mem_comps_of_connected_closed (ha.mono hG) (connected_component (ha.mono hs.sub) hd)
    refine ⟨Finset.Subset.trans hcl.1 Finset.subset_union_left, ?_⟩
    intro e he hi
    rcases Finset.mem_union.mp he with h|h
    · exact hcl.2 e h hi
    obtain ⟨z,hze,hz⟩ := Finset.not_disjoint_iff.mp hi
    exact (hn (Finset.mem_biUnion.mpr ⟨e,h,mem_meetingPieces.mpr
      ⟨hd,z,Finset.mem_inter.mpr ⟨hze,hz⟩⟩⟩)).elim
  have hlt : (comps F \ N).card < (comps G).card := by
    apply Finset.card_lt_card
    refine ⟨hclosed,?_⟩
    intro hall
    obtain ⟨e,he⟩ := hne
    have heG : e ∈ (comps G).biUnion id := by
      rw [biUnion_comps (ha.mono hG).edges_nonempty]
      exact Finset.mem_union_right _ he
    obtain ⟨D,hD,hed⟩ := Finset.mem_biUnion.mp heG
    have hd := (Finset.mem_sdiff.mp (hall hD)).1
    exact (Finset.mem_sdiff.mp (hw he)).2 ((isClosedIn_of_mem_comps hd).1 hed)
  rw [Finset.card_sdiff_of_subset (meetingFamily_subset F W),
    ← ncomp_eq_card_comps, ← ncomp_eq_card_comps] at hlt
  have hdis : Disjoint F W := Finset.disjoint_left.mpr
    (fun _ hf h => (Finset.mem_sdiff.mp (hw h)).2 hf)
  have hcard : G.card = F.card + W.card := Finset.card_union_of_disjoint hdis
  have h₁ := Finset.card_sdiff_add_card_eq_card hG
  have h₂ := Finset.card_sdiff_add_card_eq_card hs.sub
  have h₃ := ncomp_subsystem_le ha hG
  rw [hc.ncomp_eq_one ha] at h₃
  omega

theorem pieceCapacity_sum_le_twice (R : Finset (System α)) :
    (∑ C ∈ R, pieceCapacity C) ≤ 2 * R.card := by
  have h := Finset.sum_le_sum (s := R) (f := pieceCapacity)
    (g := fun _ => (2 : ℕ)) (fun C _ => by unfold pieceCapacity; split <;> decide)
  simpa [Nat.mul_comm] using h

theorem sum_pieces_union_sdiff (N R : Finset (System α)) :
    (∑ C ∈ N ∪ R, pieceCapacity C) ≤ (∑ C ∈ N \ R, pieceCapacity C) + 2 * R.card := by
  have heq : N ∪ R = (N \ R) ∪ R := by
    ext C
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [heq, Finset.sum_union (Finset.disjoint_left.mpr (fun _ hm hn =>
    (Finset.mem_sdiff.mp hm).2 hn))]
  exact Nat.add_le_add_left (pieceCapacity_sum_le_twice R) _

noncomputable def homes (F : System α) (x y : α) : Finset (System α) :=
  {compOf F x, compOf F y}

theorem homes_le (F : System α) (x y : α) : (homes F x y).card ≤ 2 := by
  simpa only [homes,Finset.card_singleton] using
    Finset.card_insert_le (compOf F x) ({compOf F y} : Finset (System α))

theorem singleton_meeting_pieces (F : System α) (x : α) :
    meetingPieces F {x} ⊆ {compOf F x} := by
  intro C hc
  obtain ⟨hc0,z,hz⟩ := mem_meetingPieces.mp hc
  obtain ⟨hze,hzc⟩ := Finset.mem_inter.mp hz
  obtain rfl := Finset.mem_singleton.mp hze
  exact Finset.mem_singleton.mpr (vertex_comp_unique hc0 hzc).symm

theorem Splits.anchors_capacity (hs : Splits H b F) (ha : InA H)
    (hpc : PieceCaps F (remark H F b)) (hw : W ⊆ H \ F)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (bx : 0 < b x) (by' : 0 < b y) (hne : x ≠ y) :
    3 * (W.card : ℤ) + 2 ≤
      ((∑ C ∈ W.biUnion (meetingPieces F) \ homes F x y, pieceCapacity C : ℕ) : ℤ) +
        4 + Excess F (remark H F b) := by
  let D : System α := {{x},{y}}
  have hm : UsesMarks H b D := by
    have h1 : ({x,y} : Finset α) ⊆ verts H :=
      Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩
    have h2 : ∀ z ∈ ({x,y} : Finset α), 0 < b z := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption
    simpa [D] using singleton_demands_marked h1 h2
  have hs' : W ∪ D ⊆ D ∪ (H \ F) := by
    rw [Finset.union_comm W D]
    exact Finset.union_subset_union (Finset.Subset.refl _) hw
  have hreq := hpc.capacity_bound ((hm.add_joins hs).mono hs')
  have hsize : ∀ e ∈ W, e.card = 3 :=
    fun e he => ha.1.card3 _ (Finset.mem_sdiff.mp (hw he)).1
  have hd : Disjoint W D := by
    refine Finset.disjoint_left.mpr ?_
    intro e he h
    have h3 := hsize e he
    simp only [D, Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> simp at h3
  have hnxy : ({x} : Finset α) ≠ {y} := by simpa using hne
  have hcard : (∑ e ∈ W ∪ D, e.card) = W.card * 3 + 2 := by
    rw [Finset.sum_union hd, Finset.sum_const_nat hsize]
    simp [D,Finset.sum_pair hnxy]
  rw [hcard] at hreq
  have hsub : (W ∪ D).biUnion (meetingPieces F) ⊆ W.biUnion (meetingPieces F) ∪ homes F x y := by
    rw [Finset.union_biUnion]
    apply Finset.union_subset_union (Finset.Subset.refl _)
    dsimp [D,homes]
    rw [Finset.biUnion_insert, Finset.singleton_biUnion]
    have hi := Finset.union_subset_union (singleton_meeting_pieces F x)
      (singleton_meeting_pieces F y)
    simpa using hi
  have h₁ := (Finset.sum_le_sum_of_subset (f := pieceCapacity) hsub).trans
    (sum_pieces_union_sdiff _ _)
  have h₂ := homes_le F x y
  omega

theorem Splits.outside_capacity (hs : Splits H b F) (ha : InA H) (hc : Connected H)
    (hpc : PieceCaps F (remark H F b)) (hu : Excess H b ≤ 6) (hw : W ⊆ H \ F)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (bx : 0 < b x) (by' : 0 < b y)
    (hne : x ≠ y) (hw2 : 2 ≤ W.card) :
    W.card ≤ ∑ C ∈ W.biUnion (meetingPieces F) \ homes F x y, pieceCapacity C := by
  have h₁ := hs.anchors_capacity ha hpc hw hx hy bx by' hne
  have h₂ := hs.partial_rank ha hc hw (Finset.card_pos.mp (by omega))
  have h₃ := hs.excess_rank ha hc
  have h₄ := pieceCapacity_sum_ge_card (W.biUnion (meetingPieces F) \ homes F x y)
  have h₅ := homes_le F x y
  have h₆ := Finset.card_sdiff_add_card_inter (W.biUnion (meetingPieces F)) (homes F x y)
  have h₇ : ((W.biUnion (meetingPieces F)) ∩ homes F x y).card ≤ (homes F x y).card :=
    Finset.card_le_card Finset.inter_subset_right
  omega

theorem Splits.only_one_trapped (hs : Splits H b F) (ha : InA H) (hc : Connected H)
    (hpc : PieceCaps F (remark H F b)) (hu : Excess H b ≤ 6)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (bx : 0 < b x) (by' : 0 < b y)
    (hne : x ≠ y) {f : Finset α} (he : e ∈ H \ F) (hf : f ∈ H \ F)
    (heh : meetingPieces F e ⊆ homes F x y) (hfh : meetingPieces F f ⊆ homes F x y) :
    e = f := by
  by_contra hn
  have hw : ({e,f} : System α) ⊆ H \ F :=
    Finset.insert_subset_iff.mpr ⟨he, Finset.singleton_subset_iff.mpr hf⟩
  have hh := hs.outside_capacity ha hc hpc hu hw hx hy bx by' hne (Finset.card_pair hn).ge
  have hsub : ({e,f} : System α).biUnion (meetingPieces F) ⊆ homes F x y := by
    rw [Finset.biUnion_insert, Finset.singleton_biUnion]
    exact Finset.union_subset heh hfh
  rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.sum_empty, Finset.card_pair hn] at hh
  omega

theorem Splits.outside_assign (hs : Splits H b F) (ha : InA H) (hc : Connected H)
    (hpc : PieceCaps F (remark H F b)) (hu : Excess H b ≤ 6)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (bx : 0 < b x) (by' : 0 < b y)
    (hne : x ≠ y) :
    ∃ a : System α → System α,
      (∀ C ∈ comps F, CanMeet C (a C)) ∧
      ∀ e ∈ H \ F, ¬ meetingPieces F e ⊆ homes F x y →
        ∃ C ∈ meetingPieces F e, C ∉ homes F x y ∧ e ∈ a C := by
  let R := homes F x y
  let D := (H \ F).filter fun e => ¬ meetingPieces F e ⊆ R
  let opt := fun e => meetingPieces F e \ R
  have hhall : ∀ W ⊆ D, W.card ≤ ∑ C ∈ W.biUnion opt, pieceCapacity C := by
    intro W hw
    have hopt : W.biUnion opt = W.biUnion (meetingPieces F) \ R := by
      ext C
      simp only [opt,Finset.mem_biUnion,Finset.mem_sdiff]
      grind
    rw [hopt]
    by_cases hw2 : 2 ≤ W.card
    · exact hs.outside_capacity ha hc hpc hu (Finset.Subset.trans hw
        (Finset.filter_subset _ _)) hx hy bx by' hne hw2
    rcases W.eq_empty_or_nonempty with hn|hn
    · simp [hn]
    obtain ⟨e,he⟩ := hn
    obtain ⟨C,hC⟩ := Finset.sdiff_nonempty.mpr (Finset.mem_filter.mp (hw he)).2
    obtain ⟨hm,hout⟩ := Finset.mem_sdiff.mp hC
    have hC' : C ∈ W.biUnion (meetingPieces F) \ R :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e,he,hm⟩,hout⟩
    exact (show W.card ≤ 1 by omega).trans ((pieceCapacity_pos C).trans
      (Finset.single_le_sum (f := pieceCapacity) (fun _ _ => Nat.zero_le _) hC'))
  obtain ⟨a,hsize,hopt,hhit,_⟩ := hall_capacity opt pieceCapacity hhall
  refine ⟨a,?_,?_⟩
  · intro C hC
    apply canMeet_of_prescribe (hpc.prescribe C hC) _ (hsize C)
    intro e he
    exact (mem_meetingPieces.mp (Finset.mem_sdiff.mp (hopt C e he).2).1).2
  · intro e he h
    obtain ⟨C,hC,hh⟩ := hhit e (Finset.mem_filter.mpr ⟨he,h⟩)
    exact ⟨C,(Finset.mem_sdiff.mp hC).1,(Finset.mem_sdiff.mp hC).2,hh⟩

end PA757
