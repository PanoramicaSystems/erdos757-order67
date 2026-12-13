module

public import SparseReduction

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
The predicates used for the induction through the U inequality.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C : System α} {x : α} {b : α → ℕ}

/-- The hereditary class in the U argument. In a subcubic system a cubic
nonempty subfamily is a union of cubic connected components. -/
structure Allowed (H : System α) : Prop where
  inA : InA H
  subcubic : Subcubic H
  noncubic : ∀ F ⊆ H, (F : System α).Nonempty → Noncubic F

/-- Outer induction hypothesis at edge count M. -/
def Earlier (α : Type*) [DecidableEq α] (M : ℕ) : Prop :=
  ∀ H : System α, Allowed H → CutFree H → H.card < M → 0 ≤ U H

/-- A counterexample taken at the first failing edge count. -/
structure Minimum (H : System α) : Prop where
  allowed : Allowed H
  free : CutFree H
  negative : U H < 0
  earlier : Earlier α H.card

/-- Keep only anchors on surviving points. -/
def restrictMarks (H : System α) (b : α → ℕ) : α → ℕ :=
  fun x => if x ∈ verts H then b x else 0

/-- Keep old anchors and add one for each lost incidence at a surviving point. -/
def remark (H F : System α) (b : α → ℕ) : α → ℕ :=
  restrictMarks F (fun x => b x + deg (H \ F) x)

/-- Total multiplicity of anchors on H. -/
def weight (H : System α) (b : α → ℕ) : ℕ := ∑ x ∈ verts H, b x

/-- Non-selected isolated points omitted after a point deletion. -/
def isolates (H : System α) (X : Finset α) : Finset α :=
  (verts H \ verts (del H X)) \ X

def CanPrescribe (H : System α) (X : Finset α) : Prop :=
  ∃ T, IsTauSet H T ∧ X ⊆ T

/-- The connected pieces of F are exactly E757.comps F. -/
structure Splits (H : System α) (b : α → ℕ) (F : System α) : Prop where
  sub : F ⊆ H
  verts_eq : verts F = verts H
  tau_eq : tau F = tau H
  free : ∀ C ∈ comps F, CutFree C
  crosses : ∀ e ∈ H \ F, ∀ C ∈ comps F, ¬ e ⊆ verts C
  sufficient : Sufficient F (remark H F b)
  excess_le : Excess F (remark H F b) ≤ Excess H b
  separates : ¬ CutFree H → ∀ C ∈ comps F, ∃ x ∈ verts H, 0 < b x ∧ x ∉ verts C

theorem deg_mem_iff : 0 < deg H x ↔ x ∈ verts H := ⟨mem_verts_of_deg_pos, one_le_deg⟩

theorem deg_mono (hf : F ⊆ H) (x : α) : deg F x ≤ deg H x := by
  apply Finset.card_le_card
  intro e he
  obtain ⟨he, hx⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hf he, hx⟩

theorem Allowed.mono (h : Allowed H) (hf : F ⊆ H) : Allowed F where
  inA := h.inA.mono hf
  subcubic x := (deg_mono hf x).trans (h.subcubic x)
  noncubic G hg := h.noncubic G (Finset.Subset.trans hg hf)

theorem Allowed.component (h : Allowed H) (hc : C ∈ comps H) : Allowed C :=
  h.mono (isClosedIn_of_mem_comps hc).1

@[simp] theorem restrictMarks_apply (hx : x ∈ verts H) :
    restrictMarks H b x = b x := ite_eq_left hx

@[simp] theorem remark_apply (hx : x ∈ verts F) :
    remark H F b x = b x + deg (H \ F) x := ite_eq_left hx

theorem Excess_eq : Excess H b = U H + (weight H b : ℤ) - 2 * (ncomp H : ℤ) := rfl

theorem deg_union {A B : System α} (hd : Disjoint A B) (x : α) :
    deg (A ∪ B) x = deg A x + deg B x := by
  unfold deg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd

theorem deg_split (hf : F ⊆ H) (x : α) :
    deg H x = deg F x + deg (H \ F) x := by
  have hd : Disjoint (H \ F) F :=
    Finset.disjoint_left.mpr fun _ he hx => (Finset.mem_sdiff.mp he).2 hx
  have he := deg_union hd x
  rw [Finset.sdiff_union_of_subset hf, Nat.add_comm] at he
  exact he

theorem Allowed.of_connected (ha : InA H) (hd : Subcubic H) (hn : Noncubic H)
    (hc : Connected H) : Allowed H where
  inA := ha
  subcubic := hd
  noncubic F hf hne := by
    rcases (H \ F).eq_empty_or_nonempty with he | he
    · have hEq := Finset.Subset.antisymm hf (Finset.sdiff_eq_empty_iff_subset.mp he)
      rw [hEq]
      exact hn
    have hg : Disjoint (H \ F) F :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 h₂
    have hk := hc.2 (H \ F) F he hne hg (Finset.sdiff_union_of_subset hf)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hk
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
    exact ⟨x, h₂, by
      have hv := one_le_deg h₁
      have hg' := deg_split hf x
      have hg'' := hd x
      omega⟩

theorem connected_of_ncomp (ha : InA H) (hc : ncomp H = 1) : Connected H := by
  have hne : H.Nonempty := by
    rcases H.eq_empty_or_nonempty with h0 | h0
    · subst H
      simp [ncomp, verts] at hc
    · exact h0
  refine ⟨hne, ?_⟩
  intro A B hna hnb _ hu
  subst H
  by_contra hn
  have hz : (verts A ∩ verts B).card = 0 := by omega
  have hv := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz)
  have hcA := one_le_ncomp (ha.mono Finset.subset_union_left).edges_nonempty hna
  have hcB := one_le_ncomp (ha.mono Finset.subset_union_right).edges_nonempty hnb
  rw [ncomp_union_of_disjoint hv] at hc
  omega

theorem connected_component (ha : InA H) (hc : C ∈ comps H) : Connected C :=
  connected_of_ncomp (ha.mono (isClosedIn_of_mem_comps hc).1) (ncomp_of_mem_comps hc)

theorem exists_minimum (hu : ¬ UStatement α) : ∃ H : System α, Minimum H := by
  classical
  let P : ℕ → Prop := fun n => ∃ H : System α, Allowed H ∧ CutFree H ∧ U H < 0 ∧ H.card = n
  have hp : ∃ n, P n := by
    unfold UStatement at hu
    push Not at hu
    obtain ⟨H, hA, hd, hn, hc, hneg⟩ := hu
    exact ⟨H.card, H, Allowed.of_connected hA hd hn hc.connected, hc, hneg, rfl⟩
  obtain ⟨H, hA, hc, hneg, he⟩ := Nat.find_spec hp
  refine ⟨H, hA, hc, hneg, ?_⟩
  intro K hK hcK hk
  by_contra! hn
  have h := Nat.find_min' hp (show P K.card from ⟨K, hK, hcK, hn, rfl⟩)
  omega

end PA757
