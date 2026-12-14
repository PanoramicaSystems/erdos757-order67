import Arithmetic
import AnchorAPI
open E757

/- Conditional bridge. Follows the edge-partition argument of
   PA757.good11_split in SparseReduction.lean, with a new potential.
   Keep this test separate from claims about unbounded degree. -/
open Erdos757EightFifteenths
namespace PA757.Pilot
variable {A B : System ℝ} {x : ℝ}

def Good73 (H : System ℝ) : Prop := 73 * tau H + 20 ≤ 33 * (verts H).card

theorem trial_penalty (ha : InA A) (na : A.Nonempty) (hx : x ∈ verts A)
    (bad : ¬ Available A x) (ih : (del A {x}).Nonempty → Good73 (del A {x})) :
    73 * tau A + 53 ≤ 33 * (verts A).card := by
  have ht := tau_del_of_forced ha.edges_nonempty (y := x)
    (fun T hT hxT => bad ⟨T, hT, hxT⟩)
  have hn := card_verts_del hx
  rcases (del A {x}).eq_empty_or_nonempty with he | he
  · rw [he, tau_empty] at ht
    have := one_le_tau ha.edges_nonempty na
    omega
  · have hg := ih he
    unfold Good73 at hg
    omega

theorem trial_split (hH : InA (A ∪ B))
    (ih : ∀ F : System ℝ, F ⊂ A ∪ B → F.Nonempty → Good73 F)
    (na : A.Nonempty) (nb : B.Nonempty) (hd : Disjoint A B)
    (hc : (verts A ∩ verts B).card ≤ 1) : Good73 (A ∪ B) := by
  have ha : A ⊂ A ∪ B := by
    obtain ⟨e, he⟩ := nb
    exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
      ⟨e, Finset.mem_union.mpr (Or.inr he), fun he' => Finset.disjoint_left.mp hd he' he⟩
  have hb : B ⊂ A ∪ B := by
    obtain ⟨e, he⟩ := na
    exact (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
      ⟨e, Finset.mem_union.mpr (Or.inl he), fun he' => Finset.disjoint_left.mp hd he he'⟩
  have hA := hH.mono ha.1
  have hB := hH.mono hb.1
  have hga := ih A ha na
  have hgb := ih B hb nb
  unfold Good73 at hga hgb ⊢
  have hu := tau_union_le hA hB
  have hn := Finset.card_union_add_card_inter (verts A) (verts B)
  rw [verts_union]
  by_cases hz : (verts A ∩ verts B).card = 0
  · omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨hyA, hyB⟩ := Finset.mem_inter.mp hy
  by_cases p : Available A y
  · by_cases q : Available B y
    · have := tau_union_saving p q
      omega
    · have := trial_penalty hB nb hyB q (ih _ ((del_strict hyB).trans hb))
      omega
  · have := trial_penalty hA na hyA p (ih _ ((del_strict hyA).trans ha))
    omega

def CutFreeClaim : Prop :=
  ∀ H : System ℝ, Allowed H → Sparse H → CutFree H → Good73 H

theorem trial_all_cuts (base : CutFreeClaim) (E : System ℝ) : Allowed E → Sparse E → E.Nonempty → Good73 E := by
  refine Finset.strongInductionOn E ?_
  intro H ih ha hs ne
  have small : ∀ F : System ℝ, F ⊂ H → F.Nonempty → Good73 F :=
    fun F hf => ih F hf (ha.mono hf.1) (sparse_subset hs hf.1)
  by_cases c : CutFree H
  · exact base H ha hs c
  · have hfail : ¬ ∀ A B : System ℝ, A.Nonempty → B.Nonempty →
        Disjoint A B → A ∪ B = H → 2 ≤ (verts A ∩ verts B).card :=
      fun h => c ⟨ne, h⟩
    push Not at hfail
    obtain ⟨A,B,na,nb,hd,eq,cut⟩ := hfail
    subst H
    exact trial_split ha.inA small na nb hd (by omega)

theorem sidon_of_cut_free (base : CutFreeClaim) {F : Finset ℝ} (h : Is45 (F : Set ℝ))
    (ne : F.Nonempty) (d : Subcubic (apEdges F)) :
    ∃ S : Finset ℝ, S ⊆ F ∧ IsSidon (S : Set ℝ) ∧
      40 * F.card + 20 ≤ 73 * S.card := by
  obtain ⟨S, sub, sid, ht⟩ := sidon_complement h
  refine ⟨S, sub, sid, ?_⟩
  rcases (apEdges F).eq_empty_or_nonempty with he | he
  · rw [he, tau_empty] at ht
    have := Finset.card_pos.mpr ne
    omega
  have ha := apEdges_inA h
  have hs := apEdges_sparse h
  have a : Allowed (apEdges F) :=
    ⟨ha, d, fun K hk nk => noncubic_of_sparse (ha.mono hk) (sparse_subset hs hk) nk⟩
  have v := Finset.card_le_card (ap_verts_subset F)
  have g := trial_all_cuts base _ a hs he
  unfold Good73 at g
  omega

end PA757.Pilot
