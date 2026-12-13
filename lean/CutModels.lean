module

public import Solution

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.

Definitions used for the proposed U inequality. The vertex set of a system is
the union of its edges. No ambient isolated vertices are counted.
-/

@[expose] public section

open E757

namespace PA757

abbrev System (α : Type*) := Finset (Finset α)

variable {α : Type*} [DecidableEq α]

/-- The two nonempty sides of a partition into edge sets always share at
least k vertices. A single nonempty edge satisfies this for every k. -/
def Linked (H : System α) (k : ℕ) : Prop :=
  H.Nonempty ∧ ∀ A B : System α, A.Nonempty → B.Nonempty →
      Disjoint A B → A ∪ B = H → k ≤ (verts A ∩ verts B).card

/-- Connectedness for nonempty systems. -/
def Connected (H : System α) : Prop := Linked H 1

/-- Connectedness with no cut vertex of the shadow. -/
def CutFree (H : System α) : Prop := Linked H 2

def Subcubic (H : System α) : Prop := ∀ x, deg H x ≤ 3

/-- In a subcubic system, some nonisolated point has degree below three. -/
def Noncubic (H : System α) : Prop := ∃ x ∈ verts H, deg H x < 3

/-- Availability in an optimal transversal. -/
def Available (H : System α) (x : α) : Prop :=
  ∃ T, IsTauSet H T ∧ x ∈ T

/-- The proposed potential. -/
noncomputable def U (H : System α) : ℤ :=
  8 * ((verts H).card : ℤ) + 7 * (H.card : ℤ) + 4 * (ncomp H : ℤ) - 33 * (tau H : ℤ)

/-- Anchor multiplicity is given by b. Every nonempty subfamily must have
at least two vertices either marked or shared with the complementary edges. -/
def Sufficient (H : System α) (b : α → ℕ) : Prop :=
  (∀ x, x ∉ verts H → b x = 0) ∧ ∀ A ⊆ H, (A : System α).Nonempty →
    2 ≤ ((verts A).filter fun x => 0 < b x ∨ x ∈ verts (H \ A)).card

noncomputable def Excess (H : System α) (b : α → ℕ) : ℤ :=
  U H + ((∑ x ∈ verts H, b x : ℕ) : ℤ) - 2 * (ncomp H : ℤ)

/-- The central abstract statement, used below as an explicit premise. -/
def UStatement (α : Type*) [DecidableEq α] : Prop :=
  ∀ H : System α, InA H → Subcubic H → Noncubic H → CutFree H → 0 ≤ U H

/-- The sparse inequality per system. -/
def Good11 (H : System α) : Prop := 11 * tau H ≤ 3 * (verts H).card + 2 * H.card

def I11 (α : Type*) [DecidableEq α] : Prop :=
  ∀ H : System α, InA H → Sparse H → Good11 H

theorem CutFree.connected {H : System α} (h : CutFree H) : Connected H :=
  ⟨h.1, fun A B ha hb hd hu => le_trans (by decide : 1 ≤ 2) (h.2 A B ha hb hd hu)⟩

theorem Connected.ncomp_eq_one {H : System α} (h : Connected H) (hH : InA H) :
    ncomp H = 1 := by
  have hc := one_le_ncomp hH.edges_nonempty h.1
  by_contra hn
  obtain ⟨A, B, hu, hd, hv, ha, hb⟩ := exists_split (show 2 ≤ ncomp H by omega)
  have hpos := h.2 A B ha hb hd hu
  rw [Finset.disjoint_iff_inter_eq_empty.mp hv, Finset.card_empty] at hpos
  omega

theorem CutFree.ncomp_eq_one {H : System α} (h : CutFree H) (hH : InA H) :
    ncomp H = 1 := h.connected.ncomp_eq_one hH

theorem CutFree.sufficient {H : System α} (h : CutFree H) {b : α → ℕ}
    (hs : ∀ x, x ∉ verts H → b x = 0)
    (hn : 2 ≤ ((verts H).filter fun x => 0 < b x).card) : Sufficient H b := by
  refine ⟨hs, ?_⟩
  intro A ha hne
  rcases (H \ A).eq_empty_or_nonempty with hm | hm
  · have he : A = H := Finset.Subset.antisymm ha (Finset.sdiff_eq_empty_iff_subset.mp hm)
    subst A
    simpa [verts] using hn
  · have hd : Disjoint A (H \ A) := by
      exact Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 h₁
    have hu : A ∪ (H \ A) = H := by rw [Finset.union_comm, Finset.sdiff_union_of_subset ha]
    apply le_trans (h.2 A (H \ A) hne hm hd hu)
    apply Finset.card_le_card
    intro x hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_filter.mpr ⟨h₁, Or.inr h₂⟩

end PA757
