module

public import Zero
public import Triple
public import CubicDeletion
public import AtMost
public import FourNo222
public import CycleEnd
public import ArithmeticPlus

/-!
Pan Arabica Systems. Private proof, 2026-12-12 UTC.
A six-elevenths bound for Sidon subsets of (4,5)-sets.

The main conclusions of this file are unconditional. For the arithmetic
statement the definitions of the public eight-fifteenths formalization
are used verbatim. No earlier numerical bound is a premise.
-/

@[expose] public section

open E757 Erdos757EightFifteenths
namespace PA757

variable {α : Type*} [DecidableEq α] [Infinite α] {H : System α}

theorem Minimum.impossible (h : Minimum H) : False := by
  have hl : Low α H.card (H.card+1) := h.earlier.low_complete
  have ht : SmallTools α H.card (H.card+1) := h.earlier.tools_complete
  have hc := h.cubicDeletion hl (h.earlier.tripleBound hl ht)
  have hop : Opposite H := h.opposite hc hl ht
  have hd : ∀ {x}, x ∈ verts H → 2 ≤ deg H x := by
    intro x hx
    have h1 := one_le_deg hx
    have h2 := (hl h.allowed h.free (Nat.lt_succ_self _)).noLeaf h.negative.le x
    omega
  have hf : Cycles.Frame H := ⟨h,hd,hop,h.atMostTwo hc hl hop,h.no222 hc hl ht,
    h.separateLeaves hc,hc⟩
  exact hf.impossible hl

/-- Noncubic, subcubic and without a cut vertex. -/
theorem subcubic_bound : UStatement α := by
  by_contra h
  obtain ⟨H,hH⟩ := exists_minimum h
  exact hH.impossible

/-- Hereditary sparsity, with no connectedness or degree restriction. -/
theorem sparse_bound : I11 α :=
  i11_of_u subcubic_bound

theorem sparse_inequality (ha : InA H) (hs : Sparse H) :
    11 * tau H ≤ 3 * (verts H).card + 2 * H.card :=
  sparse_bound H ha hs

/-- Exact isolate and component contributions for the progression system. -/
theorem sidon_bound {F : Finset ℝ} (h : Is45 (F : Set ℝ)) :
    ∃ S : Finset ℝ, S ⊆ F ∧ IsSidon (S : Set ℝ) ∧
      6 * F.card + 4 * ncomp (apEdges F) + 5 * (F \ verts (apEdges F)).card ≤ 11 * S.card :=
  arithmetic_with_isolates sparse_bound h

theorem sidon_nonempty {F : Finset ℝ} (h : Is45 (F : Set ℝ)) (hne : F.Nonempty) :
    ∃ S : Finset ℝ, S ⊆ F ∧ IsSidon (S : Set ℝ) ∧ 6 * F.card + 4 ≤ 11 * S.card :=
  arithmetic_nonempty sparse_bound h hne

theorem sidon31 {F : Finset ℝ} (h : Is45 (F : Set ℝ)) (h31 : F.card = 31) :
    tau (apEdges F) ≤ 13 ∧ 9 * tau (apEdges F) ≤ 93 + (apEdges F).card ∧
      ∃ S : Finset ℝ, S ⊆ F ∧ IsSidon (S : Set ℝ) ∧ 18 ≤ S.card :=
  arithmetic31 (through30_of_i11 sparse_bound) h h31

theorem six_elevenths_admissible : IsAdmissible (6 / 11) :=
  admissible_of_i11 sparse_bound

theorem six_elevenths_le_sSup :
    (6 / 11 : ℝ) ≤ sSup {r : ℝ | IsAdmissible r} :=
  six_elevenths_le_sSup_of_u subcubic_bound

end PA757

