import Partial
/- Two singleton requests plus joins. A localized Hall failure needs
   either no join at all or one join, with a bounded major piece.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F D W C : sys} {b : ℝ → ℕ} {e f X T : link} {x y : ℝ} {M j k : ℕ}

noncomputable def singles (x y : ℝ) : sys := {{x},{y}}
theorem single_pair_marks (hx : x ∈ verts H) (hy : y ∈ verts H) (bx : 0 < b x) (by' : 0 < b y) :
    UsesMarks H b (singles x y) := by
  have h := singleton_demands_marked (b:=b) (pair_subset hx hy)
    (by intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl <;> assumption)
  simpa [singles] using h

theorem singles_bad (ip : Incomp H x y) : ¬ CanMeet H (singles x y) := by
  rintro ⟨T,hT,hw⟩
  have h : ∀ z, {z} ∈ singles x y → z ∈ T := by
    intro z hz
    obtain ⟨u,hu⟩ := hw _ hz
    obtain ⟨hz',ht⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_singleton.mp hz' ▸ ht
  exact ip _ hT ⟨h x (by simp [singles]),h y (by simp [singles])⟩

theorem Pieces.total (p : Pieces F b) (W : sys) :
    (∑ C ∈ touched F W, val C) + 45*((marks F W b : ℤ)-2*(touched F W).card) ≤ cost F b := by
  have h := p.subset (show touched F W ⊆ comps F from touch_sub)
  simp_rw [cost_eq _ b] at h
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,← Nat.cast_sum,
    Finset.sum_const,nsmul_eq_mul] at h
  unfold marks
  rw [cost_eq]
  convert h using 1
  ring

theorem Pieces.deduct (p : Pieces F b) (hw : (touched F W).card + 1 = W.card)
    (short : Short F W (capacity b)) (hc : C ∈ touched F W) :
    val C + (((touched F W).card : ℤ)-1)*25 +
      45*((marks F W b : ℤ)-2*(touched F W).card) ≤ cost F b := by
  rw [Short,← hw] at short
  have h := deduct_other (fun C h => p.pay C (touch_sub h) (cap_one (Nat.le_of_lt_succ short) h)) hc
  exact (add_le_add_left h _).trans (p.total W)

theorem join_two (a : InA H) (sp : Splits H b F) (he : e ∈ H \ F) (hw : e ∈ W) :
    2 ≤ (touched F W).card := by
  have hsub : e ⊆ verts F := by rw [sp.verts_eq]; exact edge_subset_verts (Finset.mem_sdiff.mp he).1
  by_contra! hn
  have h : ∀ v ∈ e, compOf F v ∈ touched F W := by
    intro v hv
    exact met_from_touch hw (meeting_of_mem (mem_comps.mpr ⟨v,hsub hv,rfl⟩) hv (mem_verts_compOf (hsub hv)))
  have hne := a.edges_nonempty e (Finset.mem_sdiff.mp he).1
  obtain ⟨u,hu⟩ := hne
  apply sp.crosses e he _ (touch_sub (h u hu))
  intro v hv
  have heq := Finset.card_le_one.mp (show (touched F W).card ≤ 1 by omega) _ (h v hv) _ (h u hu)
  rw [← heq]
  exact mem_verts_compOf (hsub hv)

theorem singles_shape (a : InA H) (hw : W ⊆ singles x y ∪ (H \ F)) :
    size W = W.card + 2*(W ∩ (H \ F)).card ∧ W.card ≤ (W ∩ (H \ F)).card + 2 := by
  let J := H \ F
  have hs : W \ J ⊆ singles x y := by
    intro e he
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    exact (Finset.mem_union.mp (hw he)).resolve_right hn
  have h2 : (singles x y).card ≤ 2 := by
    unfold singles
    simpa using (Finset.card_insert_le ({x}:link) ({{y}}:sys))
  have h1 : (∑ e ∈ W \ J, e.card) = (W \ J).card := by
    have hp : ∀ e ∈ W \ J, e.card = 1 := by
      intro e he
      have hp := hs he
      simp only [singles,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl <;> simp
    rw [Finset.sum_congr rfl hp]
    simp [J]
  have h3 : (∑ e ∈ W ∩ J, e.card) = 3 * (W ∩ J).card := by
    rw [Finset.sum_congr rfl (g:=fun _ => (3:ℕ)) (fun e he =>
      a.1.card3 e (Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2).1)]
    simp [Nat.mul_comm,J]
  have hj : Disjoint (W \ J) (W ∩ J) := Finset.disjoint_left.mpr fun _ h g =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp g).2
  have := Finset.card_sdiff_add_card_inter W J
  have := Finset.card_le_card hs
  have su : (∑ e ∈ W \ J, e.card) + (∑ e ∈ W ∩ J, e.card) = size W := by
    rw [← Finset.sum_union hj,Finset.sdiff_union_inter]
    rfl
  dsimp only [J] at *
  omega

def HomeBudget (H : sys) (b : ℝ → ℕ) :=
  cost H b ≤ 153 ∨ (cost H b ≤ 183 ∧ 3 ≤ weight H b)

theorem HomeBudget.le (h : HomeBudget H b) : cost H b ≤ 183 := by unfold HomeBudget at h; omega

theorem home_large (a : InA H) (c : Connected H) (sp : Splits H b F)
    (p : Pieces F (remark H F b)) (h : HomeBudget H b) (m : UsesMarks H b (singles x y))
    (sub : W ⊆ singles x y ∪ (H \ F)) (sh : Short F W (capacity (remark H F b)))
    (he : e ∈ H \ F) (hw : e ∈ W) :
    W.card = 3 ∧ (touched F W).card = 2 ∧ W ∩ (H \ F) = {e} ∧
      ∀ C ∈ touched F W, val C ≤ 83 := by
  have hn := join_two a sp he hw
  have lt := (cap_total F W _).trans_lt sh
  have ⟨h1,h2⟩ := p.short_cost sh
  have hs : size W ≤ marks F W (remark H F b) := ((m.add_joins sp).mono sub).size_le
  have ⟨eq,small⟩ := singles_shape a sub
  have hj := Finset.card_le_card (show W ∩ (H \ F) ⊆ H \ F from Finset.inter_subset_right)
  have hh := cost_split a sp
  have full : marks F W (remark H F b) ≤ size W →
        marks F W (remark H F b) = weight H b + 3 * (H \ F).card :=
    covers_all a sp c ⟨e,he⟩ m sub (Finset.card_pos.mp (by omega))
  unfold HomeBudget at h
  have case3 : W.card = 3 := by by_contra en; have := full (by omega); omega
  have int1 : (W ∩ (H \ F)).card = 1 := by omega
  have eq2 : W ∩ (H \ F) = {e} := by
    have sub' := Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hw,he⟩)
    exact (Finset.eq_of_subset_of_card_le sub' (by simp [int1])).symm
  refine ⟨case3,by omega,eq2,?_⟩
  intro C hc
  have := p.deduct (by omega) sh hc
  by_contra! hh'
  have := full (by omega)
  omega

#print axioms home_large
end PA757.Review.Psi
