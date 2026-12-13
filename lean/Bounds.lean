import Growth
/- Consequences of the outer hypothesis and the inner hypothesis at 25.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F A B C : sys} {x y z p q : ℝ} {b : ℝ → ℕ} {M j : ℕ}

def Clear (H : sys) : Prop :=
  (∀ x, deg H x ≠ 1) ∧ (∀ x ∈ verts H, ∀ y ∈ verts H, ¬ Incomp H x y)

/-- For the inner induction below j, with the outer bound at M. -/
def Light (M j : ℕ) : Prop :=
  ∀ H, Allowed H → CutFree H → H.card ≤ M → H.card < j → val H ≤ 24 → Clear H

theorem weight_ge (s : Sufficient H b) (h : C ∈ comps H) : 2 ≤ weight C b := by
  have := (s.component h).two_le_weight
  rw [ncomp_of_mem_comps h,weight_restrictMarks] at this
  omega

theorem cost_comp_ge (s : Sufficient H b) (h : C ∈ comps H) : val C ≤ cost C b := by
  rw [cost_eq]
  have := weight_ge s h
  omega

theorem avail_cost (he : Prior M) (a : Allowed H) (s : Sufficient H b) (m : H.card ≤ M)
    (hx : x ∈ verts H) (hu : ¬ Available H x) :
    160 + 205*((isolates H {x}).card : ℤ) + 45*((b x : ℤ) + deg H x) ≤ cost H b := by
  have sub := del_strict hx
  have := he.nonneg (a.mono sub.1) (s.remark sub.1) ((Finset.card_lt_card sub).trans_le m)
  have h := cost_bad a.inA hx hu b
  dsimp only at h
  omega

theorem Prior.avail (he : Prior M) (a : Allowed H) (s : Sufficient H b) (m : H.card ≤ M)
    (h : cost H b ≤ 204) : AllAvail H := by
  intro x hx
  by_contra hu
  have := one_le_deg hx
  have := avail_cost he a s m hx hu
  omega

theorem Prior.anchor (he : Prior M) (a : Allowed H) (s : Sufficient H b) (m : H.card ≤ M)
    (h : cost H b ≤ 249) (hx : x ∈ verts H) (bx : 0 < b x) : Available H x := by
  by_contra hu
  have := one_le_deg hx
  have := avail_cost he a s m hx hu
  omega

theorem Prior.all_free (he : Prior M) (a : Allowed H) (c : CutFree H) (m : H.card ≤ M)
    (h : val H ≤ 294) : AllAvail H := by
  intro x hx
  by_contra hu
  have sub := del_strict hx
  have := he.nonneg (a.mono sub.1) (c.remark sub) ((Finset.card_lt_card sub).trans_le m)
  have hv := cost_bad a.inA hx hu 0
  dsimp only at hv
  have := one_le_deg hx
  unfold val at h
  omega

theorem Prior.component (he : Prior M) (a : Allowed H) (s : Sufficient H b) (m : H.card < M)
    (hc : C ∈ comps H) : 0 ≤ cost C b := by
  have m' := Finset.card_le_card (isClosedIn_of_mem_comps hc).1
  simpa using he.nonneg (a.component hc) (s.component hc) (by omega)

theorem Prior.subset (he : Prior M) (a : Allowed H) (s : Sufficient H b) (m : H.card < M)
    {U : Finset sys} (hU : U ⊆ comps H) : ∑ C ∈ U, cost C b ≤ cost H b :=
  (Finset.sum_le_sum_of_subset_of_nonneg hU
    (fun _ hc _ => he.component a s m hc)).trans (sum_cost a.inA b)

theorem Prior.budget (he : Prior M) (a : Allowed H) (s : Sufficient H b) (m : H.card < M)
    (hc : C ∈ comps H) : cost C b ≤ cost H b := by
  simpa using he.subset a s m (Finset.singleton_subset_iff.mpr hc)

theorem pieces_earlier (sp : Splits H b F) (m : H.card ≤ M) (m' : CutFree H → H.card < M)
    (hc : C ∈ comps F) : C.card < M := by
  have sub := (isClosedIn_of_mem_comps hc).1.trans sp.sub
  by_cases h : C = H
  · subst C
    exact m' (sp.free _ hc)
  have ss : C ⊂ H := ⟨sub,fun hh => h (Finset.Subset.antisymm sub hh)⟩
  exact (Finset.card_lt_card ss).trans_le m

theorem split_budget (he : Prior M) (a : Allowed H) (sp : Splits H b F)
    (m : H.card ≤ M) (m' : CutFree H → H.card < M) (hc : C ∈ comps F) :
    val C ≤ cost H b := by
  have hf := a.mono sp.sub
  have nn : ∀ K ∈ comps F, 0 ≤ cost K (remark H F b) := fun K hK =>
    (he K (hf.component hK) (sp.free K hK) (pieces_earlier sp m m' hK)).trans
      (cost_comp_ge sp.sufficient hK)
  exact (cost_comp_ge sp.sufficient hc).trans ((Finset.single_le_sum nn hc).trans
    ((sum_cost hf.inA _).trans (cost_split a.inA sp)))

theorem Light.leaf (l : Light M j) (he : Prior M) (a : Allowed H) (s : Sufficient H b)
    (m : H.card ≤ M) (n : H.card < j) (dx : deg H x = 1) : 25 ≤ cost H b := by
  by_contra! h
  by_cases c : CutFree H
  · have := val_le_cost a.inA c.connected s
    exact (l _ a c m n (by omega)).1 x dx
  obtain ⟨F,sp⟩ := he.splits_of_cut a s m c (by omega)
  have hx : x ∈ verts F := by
    rw [sp.verts_eq]
    exact mem_verts_of_deg_pos (by omega)
  have hc : compOf F x ∈ comps F := mem_comps.mpr ⟨x,hx,rfl⟩
  have := one_le_deg (mem_verts_compOf hx)
  have := deg_mono ((isClosedIn_of_mem_comps hc).1.trans sp.sub) x
  have := split_budget he a sp m (fun hc => (c hc).elim) hc
  have := sp.component_card_le hc
  exact (l _ ((a.mono sp.sub).component hc) (sp.free _ hc) (by omega) (by omega)
    (by omega)).1 x (by omega)

theorem Light.simple (l : Light M j) (a : Allowed H) (c : CutFree H) (m : H.card + 2 ≤ M)
    (n : H.card + 2 < j) (h : val H ≤ 83) (f : Fork H z p q) : False := by
  obtain ⟨y,w,r⟩ := fork_result f a c.connected
  have := r.bound
  exact (l _ r.allowed (r.free c) (by rw [r.card]; omega) (by rw [r.card]; omega)
    (by omega)).1 w r.leaf

theorem Light.marked (l : Light M j) (he : Prior M) (a : Allowed H) (c : Connected H)
    (s : Sufficient H b) (m : H.card + 2 ≤ M) (n : H.card + 2 < j)
    (h : cost H b ≤ 128) (hz : 0 < b z) (hp : 0 < b p) (hq : 0 < b q)
    (f : Fork H z p q) : False := by
  obtain ⟨y,w,r⟩ := fork_result f a c
  obtain ⟨d,hd,v⟩ := r.budget s hz hp hq
  have := l.leaf he r.allowed hd (by rw [r.card]; omega) (by rw [r.card]; omega) r.leaf
  omega

#print axioms Light.marked
end PA757.Review.Psi
