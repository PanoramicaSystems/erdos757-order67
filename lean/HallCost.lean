import Reserve
/- Marked capacities, the exact cost of a deficient demand family,
   and the case of two demands on one piece.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F D W A B C : sys} {b : ℝ → ℕ} {e f : link} {x y : ℝ} {M j : ℕ}

def BadPair (C : sys) (b : ℝ → ℕ) :=
    ∃ x ∈ verts C, ∃ y ∈ verts C, 0 < b x ∧ 0 < b y ∧ Incomp C x y
open scoped Classical in
noncomputable def capacity (b : ℝ → ℕ) (C : sys) := if BadPair C b then (1:ℕ) else 2
def LowMarks (F : sys) (b : ℝ → ℕ) := ∀ x ∈ verts F, 0 < b x → deg F x ≤ 2
noncomputable def marks (F W : sys) (b : ℝ → ℕ) := ∑ C ∈ touched F W, weight C b
def size (W : sys) := ∑ e ∈ W, e.card

structure Pieces (F : sys) (b : ℝ → ℕ) : Prop where
  a : Allowed F
  s : Sufficient F b
  free : ∀ C ∈ comps F, CutFree C
  pos : ∀ C ∈ comps F, 0 ≤ val C
  pay : ∀ C ∈ comps F, BadPair C b → 25 ≤ val C
  av : ∀ C ∈ comps F, AllAvail C

theorem cap_range (b : ℝ → ℕ) (C : sys) : 1 ≤ capacity b C ∧ capacity b C ≤ 2 := by
  classical
  unfold capacity
  split <;> omega

theorem cap_bad : capacity b C = 1 ↔ BadPair C b := by
  classical
  simp [capacity]

theorem mark_of (m : UsesMarks F b D) (hx : x ∈ verts D) : 0 < b x :=
  (one_le_deg hx).trans (m.count _ (m.onVerts hx))

theorem LowMarks.split (lm : LowMarks H b) (a : Allowed H) (sp : Splits H b F) :
    LowMarks F (remark H F b) := by
  intro x hx h
  rw [remark_apply hx] at h
  have := deg_split sp.sub x
  by_cases hb : 0 < b x
  · have := lm _ (verts_mono sp.sub hx) hb
    omega
  have := a.subcubic x
  omega

theorem LowMarks.piece (lm : LowMarks F b) (hc : C ∈ comps F) :
    LowMarks C (restrictMarks C b) := by
  intro x hx h
  rw [restrictMarks_apply hx] at h
  rw [component_deg hc hx]
  exact lm _ (verts_mono (isClosedIn_of_mem_comps hc).1 hx) h

theorem make_pieces (he : Prior M) (l : Light M j) (a : Allowed F)
    (s : Sufficient F b) (cf : ∀ C ∈ comps F, CutFree C)
    (m : ∀ C ∈ comps F, C.card < M) (n : ∀ C ∈ comps F, C.card < j)
    (av : ∀ C ∈ comps F, AllAvail C) : Pieces F b := by
  refine ⟨a,s,cf,fun C hc => he _ (a.component hc) (cf C hc) (m C hc),?_,av⟩
  rintro C hc ⟨x,hx,y,hy,_,_,bad⟩
  by_contra! h
  exact (l _ (a.component hc) (cf C hc) (m C hc).le (n C hc) (by omega)).2 _ hx _ hy bad

theorem split_pieces (he : Prior M) (l : Light M j) (a : Allowed H) (sp : Splits H b F)
    (m : H.card ≤ M) (m' : CutFree H → H.card < M) (n : H.card < j) (h : cost H b ≤ 294) :
    Pieces F (remark H F b) := by
  have af := a.mono sp.sub
  refine make_pieces he l af sp.sufficient sp.free (fun _ hc => pieces_earlier sp m m' hc)
    (fun _ hc => (sp.component_card_le hc).trans_lt n) ?_
  intro C hc
  exact he.all_free (af.component hc) (sp.free C hc) ((sp.component_card_le hc).trans m)
    ((split_budget he a sp m m' hc).trans h)

theorem split_all_pieces (he : Prior M) (l : Light M j) (a : Allowed H) (sp : Splits H b F)
    (m : H.card < M) (n : H.card < j) (v : AllAvail H) :
    Pieces F (remark H F b) := by
  have af := a.mono sp.sub
  refine make_pieces he l af sp.sufficient sp.free (fun _ hc => (sp.component_card_le hc).trans_lt m)
    (fun _ hc => (sp.component_card_le hc).trans_lt n) ?_
  intro C hc
  have cl := isClosedIn_of_mem_comps hc
  have heq : C ∪ (F \ C) = F := by rw [Finset.union_comm,Finset.sdiff_union_of_subset cl.1]
  exact avail_left (by rw [heq]; exact af.inA) (closed_complement_disjoint cl)
    (by rw [heq]; exact (preserve_all sp.sub sp.tau_eq v).2)

theorem cap_total (F W : sys) (b : ℝ → ℕ) :
    (touched F W).card ≤ ∑ C ∈ touched F W, capacity b C := by
  simpa using (Finset.sum_le_sum (s:=touched F W) (f:=fun _ => 1)
    (g:=capacity b) (fun C _ => (cap_range b C).1))

namespace Pieces
variable (p : Pieces F b)
include p

theorem nonneg (hc : C ∈ comps F) : 0 ≤ cost C b :=
  (p.pos C hc).trans (cost_comp_ge p.s hc)
theorem subset {U : Finset sys} (hu : U ⊆ comps F) :
    ∑ C ∈ U, cost C b ≤ cost F b :=
  (Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ h _ => p.nonneg h)).trans (sum_cost p.a.inA b)

theorem budget (hc : C ∈ comps F) : cost C b ≤ cost F b := by
  simpa using p.subset (Finset.singleton_subset_iff.mpr hc)
theorem bound (hc : C ∈ comps F) : val C ≤ cost F b :=
  (cost_comp_ge p.s hc).trans (p.budget hc)

theorem permits (m : UsesMarks F b D) : Permits F D (capacity b) := by
  classical
  intro C hc X sub inc h
  rcases X.eq_empty_or_nonempty with rfl|hx
  · exact empty_meet (p.a.component hc).inA
  by_cases h1 : X.card = 1
  · obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨x,hx,xC⟩ := met_point (inc e (Finset.mem_singleton_self e))
    obtain ⟨T,hT,hxT⟩ := p.av C hc x xC
    refine ⟨T,hT,?_⟩
    intro f hf
    rw [Finset.mem_singleton.mp hf]
    exact ⟨x,Finset.mem_inter.mpr ⟨hx,hxT⟩⟩
  have := hx.card_pos
  have := cap_range b C
  obtain ⟨e,f,_,rfl⟩ := Finset.card_eq_two.mp (show X.card = 2 by omega)
  have he := Finset.mem_insert_self e ({f}:sys)
  have hf : f ∈ ({e,f} : sys) := by simp
  obtain ⟨x,hx,hx'⟩ := met_point (inc _ he)
  obtain ⟨y,hy,hy'⟩ := met_point (inc _ hf)
  exact pair_meet hx hy (fun ip => by
    have hz := cap_bad.mpr (show BadPair C b from
      ⟨x,hx',y,hy',mark_of m (mem_verts_of_mem (sub he) hx),mark_of m
        (mem_verts_of_mem (sub hf) hy),ip⟩)
    omega)

theorem local_cost (hc : C ∈ comps F) :
    45*((weight C b : ℤ)-2) + 25*(2-(capacity b C : ℤ)) ≤ cost C b := by
  have h : capacity b C = 1 → 25 ≤ val C := fun e => p.pay C hc (cap_bad.mp e)
  have := p.pos _ hc
  have := cap_range b C
  rw [cost_eq]
  omega

theorem total_cost (W : sys) :
    45*((marks F W b : ℤ)-2*(touched F W).card) +
      25*(2*((touched F W).card : ℤ)-(∑ C ∈ touched F W, capacity b C : ℕ)) ≤ cost F b := by
  have h := (Finset.sum_le_sum (s:=touched F W) (fun _ hc => p.local_cost (touch_sub hc))).trans
    (p.subset touch_sub)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_sum,← Nat.cast_sum,nsmul_eq_mul] at h
  unfold marks
  omega

theorem short_cost (h : Short F W (capacity b)) :
    45*((marks F W b : ℤ)-2*(touched F W).card) + 25*(2*((touched F W).card : ℤ)-W.card+1)
        ≤ cost F b ∧
    45*((marks F W b : ℤ)-2*W.card+2)+25*((W.card : ℤ)-1) ≤ cost F b := by
  have := p.total_cost W
  have := cap_total F W b
  unfold Short at h
  omega

theorem failure (m : UsesMarks F b D) (ne : ∀ e ∈ D, e.Nonempty) (bad : ¬ CanMeet F D) :
    ∃ W ⊆ D, Short F W (capacity b) ∧ ¬ Works F W ∧ 2 ≤ W.card ∧
      1 ≤ (touched F W).card ∧ size W ≤ marks F W b := by
  obtain ⟨W,hw,h,h'⟩ := short_failure (p.permits m) (fun v => bad (v.meet p.a.inA))
  have hh := h
  unfold Short at hh
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨C,hc⟩ := meetingPieces_nonempty (ne e (hw he))
    ((edge_subset_verts (hw he)).trans m.onVerts)
  have ht : 1 ≤ (touched F W).card := Finset.card_pos.mpr ⟨C,met_from_touch he hc⟩
  have := cap_total F W b
  exact ⟨W,hw,h,h',by omega,ht,(m.mono hw).size_le⟩

theorem all_marks (h : cost F b ≤ 24) (m : UsesMarks F b D) (ne : ∀ e ∈ D, e.Nonempty) :
    CanMeet F D := by
  by_contra bad
  obtain ⟨W,hw,short,_,_,_,hs⟩ := p.failure m ne bad
  have hh : marks F W b ≤ ∑ C ∈ touched F W, capacity b C := by
    apply Finset.sum_le_sum
    intro C hc
    have := (p.budget (touch_sub hc)).trans h
    have := p.local_cost (touch_sub hc)
    have := cap_range b C
    have := weight_ge p.s (touch_sub hc)
    omega
  have zz : W.card ≤ size W := by
    simpa [size] using Finset.sum_le_sum (s:=W) (f:=fun _ => (1:ℕ)) (g:=Finset.card)
      (fun e he => (ne e (hw he)).card_pos)
  exact (Nat.not_lt_of_le (zz.trans (hs.trans hh))) short

end Pieces
#print axioms Pieces.short_cost
#print axioms Pieces.failure
end PA757.Review.Psi
