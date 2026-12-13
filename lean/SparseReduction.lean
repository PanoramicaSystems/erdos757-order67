module

public import CutModels

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.

Reduction from the proposed U inequality for a system with no shadow cut
to 11τ ≤ 3n + 2m for all sparse systems in the class. No enumeration.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H A B : System α} {x : α}

theorem sparse_subset (hs : Sparse H) (h : A ⊆ H) : Sparse A := by
  intro S hS
  apply le_trans _ (hs S hS)
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro e he
  obtain ⟨ha, hsub⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨h ha, hsub⟩

theorem sparse_count (hH : InA H) (hs : Sparse H) (hne : H.Nonempty) :
    H.card + 2 ≤ (verts H).card := by
  have hc := one_le_ncomp hH.edges_nonempty hne
  have hn := card_add_two_ncomp_le hH.1.card3 hs
  omega

theorem noncubic_of_sparse (hH : InA H) (hs : Sparse H) (hne : H.Nonempty) :
    Noncubic H := by
  by_contra hu
  unfold Noncubic at hu
  push Not at hu
  have h := Finset.sum_le_sum (s := verts H) (f := fun _ => (3 : ℕ))
    (g := deg H) hu
  rw [sum_deg_eq hH.1, Finset.sum_const, smul_eq_mul] at h
  have := sparse_count hH hs hne
  omega

theorem del_strict (hx : x ∈ verts H) : del H {x} ⊂ H := by
  apply (Finset.ssubset_iff_of_subset (show del H {x} ⊆ H from Finset.filter_subset _ _)).mpr
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
  exact ⟨e, he, by simp [del, show x ∈ e from hxe]⟩

theorem transversal_union {P Q : Finset α}
    (hp : IsTransversal A P) (hq : IsTransversal B Q) :
    IsTransversal (A ∪ B) (P ∪ Q) := by
  intro e he
  rcases Finset.mem_union.mp he with ha | hb
  · exact isTransversal_mono Finset.subset_union_left hp e ha
  · exact isTransversal_mono Finset.subset_union_right hq e hb

theorem tau_union_le (ha : InA A) (hb : InA B) : tau (A ∪ B) ≤ tau A + tau B := by
  obtain ⟨P, hp, -⟩ := exists_tauSet ha.edges_nonempty
  obtain ⟨Q, hq, -⟩ := exists_tauSet hb.edges_nonempty
  have h := tau_le_card (transversal_union hp.1 hq.1)
  rw [← hp.2, ← hq.2]
  exact h.trans (Finset.card_union_le _ _)

theorem tau_union_saving (ha : Available A x) (hb : Available B x) :
    tau (A ∪ B) + 1 ≤ tau A + tau B := by
  obtain ⟨P, hp, hpx⟩ := ha
  obtain ⟨Q, hq, hqx⟩ := hb
  have h := tau_le_card (transversal_union hp.1 hq.1)
  have hpos : 0 < (P ∩ Q).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hpx, hqx⟩⟩
  have hc := Finset.card_union_add_card_inter P Q
  rw [← hp.2, ← hq.2]
  omega

/-- If an incident point is unavailable then its branch has at least five spare units. -/
theorem unavailable_penalty (ha : InA A) (hx : x ∈ verts A)
    (hbad : ¬ Available A x) (hsmall : Good11 (del A {x})) :
    11 * tau A + 5 ≤ 3 * (verts A).card + 2 * A.card := by
  have ht := tau_del_of_forced ha.edges_nonempty (y := x)
    (fun T hT hxT => hbad ⟨T, hT, hxT⟩)
  have hn := card_verts_del hx
  have hm := card_eq_card_del_add_deg A x
  have hd := one_le_deg hx
  unfold Good11 at hsmall
  omega

/-- Split along an edge partition whose vertex intersection has size at most one.
Each side and the deletions needed within it use only the strict-subsystem premise. -/
theorem good11_split (hH : InA (A ∪ B))
    (hsmall : ∀ F : System α, F ⊂ A ∪ B → Good11 F)
    (hna : A.Nonempty) (hnb : B.Nonempty) (hd : Disjoint A B)
    (hcut : (verts A ∩ verts B).card ≤ 1) : Good11 (A ∪ B) := by
  have ha : A ⊂ A ∪ B := by
    obtain ⟨e, he⟩ := hnb
    exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
      ⟨e, Finset.mem_union.mpr (Or.inr he), fun he' => Finset.disjoint_left.mp hd he' he⟩
  have hb : B ⊂ A ∪ B := by
    obtain ⟨e, he⟩ := hna
    exact (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
      ⟨e, Finset.mem_union.mpr (Or.inl he), Finset.disjoint_left.mp hd he⟩
  have hA := hH.mono ha.1
  have hB := hH.mono hb.1
  have hga := hsmall A ha
  have hgb := hsmall B hb
  unfold Good11 at hga hgb ⊢
  have hu := tau_union_le hA hB
  have hn := Finset.card_union_add_card_inter (verts A) (verts B)
  rw [verts_union, Finset.card_union_of_disjoint hd]
  by_cases hzero : (verts A ∩ verts B).card = 0
  · omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
  obtain ⟨hax, hbx⟩ := Finset.mem_inter.mp hx
  by_cases hp : Available A x
  · by_cases hq : Available B x
    · have hs := tau_union_saving hp hq
      omega
    · have hpen := unavailable_penalty hB hbx hq (hsmall _ ((del_strict hbx).trans hb))
      omega
  · have hpen := unavailable_penalty hA hax hp (hsmall _ ((del_strict hax).trans ha))
    omega

/-- The full sparse I11 conclusion from the one explicit U hypothesis. -/
theorem i11_of_u (hu : UStatement α) : I11 α := by
  intro E
  refine Finset.strongInductionOn E ?_
  intro H ih hH hs
  rcases H.eq_empty_or_nonempty with h0 | hne
  · subst H
    simp [Good11, tau_empty]
  have hsmall : ∀ F : System α, F ⊂ H → Good11 F :=
    fun F hf => ih F hf (hH.mono hf.1) (sparse_subset hs hf.1)
  by_cases hc : CutFree H
  · by_cases hdeg : Subcubic H
    · have hU := hu H hH hdeg (noncubic_of_sparse hH hs hne) hc
      have hk := sparse_count hH hs hne
      have hn := hc.ncomp_eq_one hH
      unfold U at hU
      unfold Good11
      omega
    · unfold Subcubic at hdeg
      push Not at hdeg
      obtain ⟨x, hx⟩ := hdeg
      have hxv := mem_verts_of_deg_pos (show 0 < deg H x by omega)
      have hdel := hsmall _ (del_strict hxv)
      have ht := tau_le_tau_del_add_one hH.edges_nonempty x
      have hn := card_verts_del hxv
      have hm := card_eq_card_del_add_deg H x
      unfold Good11 at hdel ⊢
      omega
  · have hfail : ¬ ∀ A B : System α, A.Nonempty → B.Nonempty →
        Disjoint A B → A ∪ B = H → 2 ≤ (verts A ∩ verts B).card :=
      fun h => hc ⟨hne, h⟩
    push Not at hfail
    obtain ⟨A, B, hna, hnb, hd, hu', hcut⟩ := hfail
    subst H
    exact good11_split hH hsmall hna hnb hd (by omega)

end PA757
