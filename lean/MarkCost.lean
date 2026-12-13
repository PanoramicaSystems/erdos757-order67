import Pack
/- The budgets in Local §1. The cost does not include an ambient
   component-count term. Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F A B C : sys} {T X : link} {x y : ℝ} {b : ℝ → ℕ} {M : ℕ}

noncomputable def cost (H : sys) (b : ℝ → ℕ) : ℤ :=
  162 * ((verts H).card : ℤ) + 135 * H.card - 657 * tau H - 2 * J H + 45 * weight H b
noncomputable def val (H : sys) : ℤ := cost H 0 + 90

/-- The outer induction hypothesis for the cut-free class. -/
def Prior (M : ℕ) : Prop := ∀ H, Allowed H → CutFree H → H.card < M → 0 ≤ val H
def AllAvail (H : sys) := ∀ x ∈ verts H, Available H x

@[simp] theorem wz (H : sys) : weight H 0 = 0 := by simp [weight]
theorem val_eq (H : sys) : val H = 162 * ((verts H).card : ℤ) + 135 * H.card
    - 657 * tau H - 2 * J H + 90 := by simp [val,cost]
theorem cost_eq (H : sys) (b : ℝ → ℕ) : cost H b = val H + 45 * ((weight H b : ℤ) - 2) := by
  rw [val_eq]
  unfold cost
  omega
theorem val_z (H : sys) :
    val H = 9 * Num.z (verts H).card H.card (tau H) - 2 * J H := by
  rw [val_eq]
  unfold Num.z
  omega
@[simp] theorem cost_restrict (H : sys) (b : ℝ → ℕ) : cost H (restrictMarks H b) = cost H b := by
  simp [cost]
theorem val_le_cost (a : InA H) (c : Connected H) (s : Sufficient H b) : val H ≤ cost H b := by
  have := s.two_le_weight
  rw [c.ncomp_eq_one a] at this
  rw [cost_eq]
  omega

theorem sum_cost (a : InA H) (b : ℝ → ℕ) :
    ∑ C ∈ comps H, cost C b ≤ cost H b := by
  have := J_components a
  unfold cost
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Nat.cast_sum,
    sum_card_verts_comps a.edges_nonempty,sum_card_comps a.edges_nonempty,
    ← tau_eq_sum_comps a.edges_nonempty,sum_weight_comps a]
  omega

theorem cost_union (ha : InA (A ∪ B)) (hd : Disjoint A B)
    (hv : Disjoint (verts A) (verts B)) (b : ℝ → ℕ) :
    cost A (restrictMarks A b) + cost B (restrictMarks B b) ≤ cost (A ∪ B) b := by
  rw [cost_restrict,cost_restrict]
  have := J_union A B
  unfold cost
  rw [verts_union,Finset.card_union_of_disjoint hv,Finset.card_union_of_disjoint hd,
    tau_union_of_disjoint (ha.mono Finset.subset_union_left).edges_nonempty
      (ha.mono Finset.subset_union_right).edges_nonempty hv,weight_union hv]
  omega

theorem cost_active (hd : Disjoint A B) (hi : verts A ∩ verts B = {x})
    (av : Available A x) (bv : Available B x) (b : ℝ → ℕ) :
    cost A (branchMarks A b x) + cost B (branchMarks B b x) + 405 ≤ cost (A ∪ B) b := by
  have := weight_cut hi b
  have := J_union A B
  have := tau_union_saving av bv
  have h := Finset.card_union_add_card_inter (verts A) (verts B)
  rw [hi,Finset.card_singleton] at h
  unfold cost
  rw [verts_union,Finset.card_union_of_disjoint hd]
  omega

theorem cost_change (ha : InA H) (hf : F ⊆ H) (b : ℝ → ℕ) :
    cost F (remark H F b) + 205*((verts H \ verts F).card : ℤ) ≤
      cost H b + 657*((tau H : ℤ) - tau F) := by
  have := J_loss hf
  have := weight_remark_le ha hf b
  have := Finset.card_sdiff_add_card_eq_card (verts_mono hf)
  have := Finset.card_sdiff_add_card_eq_card hf
  unfold cost
  omega

theorem cost_split (ha : InA H) (s : Splits H b F) : cost F (remark H F b) ≤ cost H b := by
  have := cost_change ha s.sub b
  rw [s.tau_eq] at this
  omega

theorem cost_delete (ha : InA H) (hx : X ⊆ verts H) (b : ℝ → ℕ) :
    let F := del H X
    cost F (remark H F b) ≤ cost H b - 160*(X.card : ℤ) -
      205*(isolates H X).card - 45*(∑ x ∈ X, (b x + deg H x) : ℕ) +
        657*((tau H : ℤ) - tau F) := by
  have hh := J_loss (del_subset H X)
  rw [removed_count hx] at hh
  have := weight_del_le ha hx b
  have := card_verts_eq_del hx
  have := Finset.card_sdiff_add_card_eq_card (del_subset H X)
  dsimp only
  unfold cost
  omega

theorem cost_one (ha : InA H) (hx : x ∈ verts H) (b : ℝ → ℕ) :
    let F := del H {x}
    cost F (remark H F b) ≤ cost H b - 160 -
      205*(isolates H {x}).card - 45*((b x : ℤ) + deg H x) +
        657*((tau H : ℤ) - tau F) := by
  simpa using cost_delete ha (Finset.singleton_subset_iff.mpr hx) b

theorem cost_pair (ha : InA H) (hx : x ∈ verts H) (hy : y ∈ verts H)
    (hne : x ≠ y) (b : ℝ → ℕ) :
    let F := del H {x,y}
    cost F (remark H F b) ≤ cost H b - 320 -
      205*(isolates H {x,y}).card - 45*((b x : ℤ) + deg H x + (b y + (deg H y : ℤ))) +
        657*((tau H : ℤ) - tau F) := by
  have hv : ({x,y} : link) ⊆ verts H := Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩
  have hi := cost_delete ha hv b
  simp only [Finset.card_pair hne,Finset.sum_pair hne,Nat.cast_add] at hi
  dsimp only
  omega

theorem cost_bad (ha : InA H) (hx : x ∈ verts H) (hu : ¬ Available H x) (b : ℝ → ℕ) :
    let F := del H {x}
    cost F (remark H F b) ≤ cost H b - 160 - 205*(isolates H {x}).card -
      45*((b x : ℤ) + deg H x) := by
  have ht : tau (del H {x}) = tau H :=
    tau_del_of_forced ha.edges_nonempty (fun T hT hh => hu ⟨T,hT,hh⟩)
  have h := cost_one ha hx b
  dsimp only at h ⊢
  omega

theorem cost_sub (_ha : InA H) (hf : F ⊆ H) (hs : Pack H T) (heq : T.card = J H)
    {d : ℝ → ℕ} :
    cost F d ≤ cost H b - 162*((verts H \ verts F).card : ℤ) -
      135*(H \ F).card + 657*((tau H : ℤ) - tau F) +
      2*(T \ verts F).card + 45*((weight F d : ℤ) - weight H b) := by
  have := pack_loss hs hf
  have := Finset.card_sdiff_add_card_eq_card (verts_mono hf)
  have := Finset.card_sdiff_add_card_eq_card hf
  unfold cost
  omega

#print axioms cost_delete
#print axioms cost_active
end PA757.Review.Psi
