module

public import SplitJoin

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.

At a binary cut, if one side cannot use the shared point in a minimum
transversal, remove just its edges there. This avoids grouping all the
branches around a cut vertex at once.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F G A B C : System α} {x p : α} {b : α → ℕ}

def SplitBound (H : System α) (b : α → ℕ) : Prop :=
  0 ≤ Excess H b ∧ (Excess H b ≤ 10 → ∃ F : System α, Splits H b F)

def SplitIH (H : System α) : Prop :=
  ∀ F : System α, F ⊂ H → ∀ d : α → ℕ, Sufficient F d → SplitBound F d

theorem lost_mark_cost (ha : InA H) (hf : F ⊆ H) (ht : tau F = tau H)
    (hk : ncomp F + (verts H \ verts F).card ≤ ncomp H + 2 * (H \ F).card)
    (b : α → ℕ) :
    Excess F (remark H F b) + 11 * ((verts H \ verts F).card : ℤ) ≤ Excess H b := by
  have hw := weight_remark_le ha hf b
  have hn := Finset.card_sdiff_add_card_eq_card (verts_mono hf)
  have hm := Finset.card_sdiff_add_card_eq_card hf
  rw [Excess_eq, Excess_eq]
  unfold U
  omega

theorem inactive_bound (ha : InA (A ∪ B)) (hc : Connected (A ∪ B))
    (hb : Sufficient (A ∪ B) b) (hna : A.Nonempty) (hnb : B.Nonempty)
    (hd : Disjoint A B) (hi : verts A ∩ verts B = {p})
    (hp : ¬ Available A p) (ih : SplitIH (A ∪ B)) : SplitBound (A ∪ B) b := by
  let R := del A {p}
  let F := R ∪ B
  have hA := ha.mono Finset.subset_union_left
  have hB := ha.mono Finset.subset_union_right
  obtain ⟨hpA, hpB⟩ := Finset.mem_inter.mp (show p ∈ verts A ∩ verts B by simp [hi])
  have hr : R ⊆ A := del_subset _ _
  have hf : F ⊆ A ∪ B := Finset.union_subset_union hr (Finset.Subset.refl _)
  have hdr := hd.mono_left hr
  have hdv : Disjoint (verts R) (verts B) := by
    apply Finset.disjoint_left.mpr
    intro x hxR hxB
    have h := Finset.mem_inter.mpr ⟨verts_mono hr hxR,hxB⟩
    rw [hi] at h
    exact Finset.disjoint_left.mp (disjoint_verts_del A {p}) hxR h
  have hm : (A ∪ B).card = F.card + deg A p := by
    have := card_eq_card_del_add_deg A p
    change A.card = R.card + deg A p at this
    unfold F
    rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hdr]
    omega
  have hstrict : F ⊂ A ∪ B := by
    refine ⟨hf, ?_⟩
    intro h
    have := Finset.card_le_card h
    have hdeg := one_le_deg hpA
    omega
  have ht : tau F = tau (A ∪ B) := by
    apply le_antisymm (tau_mono ha.edges_nonempty hf)
    have he : tau R = tau A := tau_del_of_forced hA.edges_nonempty
      (fun T hT hx => hp ⟨T,hT,hx⟩)
    unfold F
    rw [tau_union_of_disjoint (hA.mono hr).edges_nonempty hB.edges_nonempty hdv,he]
    exact tau_union_le hA hB
  have hk : ncomp F + (verts (A ∪ B) \ verts F).card ≤
      ncomp (A ∪ B) + 2 * ((A ∪ B) \ F).card := by
    have hncA := (hc.left_of_cut hna hd hi).ncomp_eq_one hA
    have hc' : Connected (B ∪ A) := by rw [Finset.union_comm]; exact hc
    have hncB := (hc'.left_of_cut hnb hd.symm
      ((Finset.inter_comm _ _).trans hi)).ncomp_eq_one hB
    have hnc := hc.ncomp_eq_one ha
    have hk := (ncomp_del_add_lost_le hncA hpA).trans (card_nbrs_le hA.1 p)
    have hn := card_verts_del hpA
    have hvA := Finset.card_union_add_card_inter (verts A) (verts B)
    rw [hi, Finset.card_singleton, ← verts_union] at hvA
    have hvF : (verts F).card = (verts R).card + (verts B).card := by
      unfold F
      rw [verts_union, Finset.card_union_of_disjoint hdv]
    have hnf : ncomp F = ncomp R + ncomp B := ncomp_union_of_disjoint hdv
    have hs := Finset.card_sdiff_add_card_eq_card (verts_mono hf)
    have hs' := Finset.card_sdiff_add_card_eq_card hf
    unfold R at hvF hnf
    omega
  have hcost := lost_mark_cost ha hf ht hk b
  obtain ⟨hn,hs⟩ := ih F hstrict _ (hb.remark hf)
  refine ⟨by omega, ?_⟩
  intro hsmall
  have hverts : verts F = verts (A ∪ B) := by
    have he : (verts (A ∪ B) \ verts F).card = 0 := by omega
    exact Finset.Subset.antisymm (verts_mono hf)
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp he))
  obtain ⟨G,hg⟩ := hs (by omega)
  refine ⟨G,hg.expand ha hf hverts ht (by omega) ?_ ?_⟩
  · intro e he C hcf hcc hes
    obtain ⟨he, hne⟩ := Finset.mem_sdiff.mp he
    have heA := (Finset.mem_union.mp he).resolve_right
      (fun h => hne (Finset.mem_union_right _ h))
    have hp : p ∈ e := by
      by_contra hp
      exact hne (Finset.mem_union_left _ (show e ∈ R by simp [R, del, heA, hp]))
    rcases hcc.across hcf hdr hdv with hcr | hcb
    · exact Finset.disjoint_left.mp hdv (verts_mono hcr (hes hp)) hpB
    · have hsub : e ⊆ ({p} : Finset α) := by
        rw [← hi]
        exact fun x hx => Finset.mem_inter.mpr
          ⟨mem_verts_of_mem heA hx, verts_mono hcb (hes hx)⟩
      have h3 := hA.1.card3 e heA
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_singleton] at h1
      omega
  · intro C hcf hcc
    rcases hcc.across hcf hdr hdv with hcr|hcb
    · have hb' : Sufficient (B ∪ A) b := by rw [Finset.union_comm]; exact hb
      obtain ⟨x,hx,hb,hn⟩ := hb'.away hnb (by rw [Finset.inter_comm,hi, Finset.card_singleton])
      exact ⟨x, verts_mono Finset.subset_union_right hx, hb,
        fun h => hn (verts_mono hr (verts_mono hcr h))⟩
    · obtain ⟨x,hx,hb,hn⟩ := hb.away hna (by rw [hi, Finset.card_singleton])
      exact ⟨x, verts_mono Finset.subset_union_left hx, hb, fun h => hn (verts_mono hcb h)⟩

end PA757
