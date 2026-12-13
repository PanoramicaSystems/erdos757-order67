import MarkCost
/- Local §1. Adapted from PA757.Inactive and PA757.Splitting for the
   different potential, including the all-available and duplicate versions.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F G A B C : sys} {x p : ℝ} {b : ℝ → ℕ} {M : ℕ}

def Splittable (H : sys) (b : ℝ → ℕ) :=
  cost H b ≤ 204 ∨ cost H b ≤ 404 ∧ AllAvail H
def SplitRule (H : sys) (b : ℝ → ℕ) : Prop :=
  0 ≤ cost H b ∧ (Splittable H b → ∃ F, Splits H b F)
def SplitBelow (H : sys) : Prop :=
  ∀ F ⊂ H, ∀ d, Sufficient F d → SplitRule F d

theorem preserve_all (hf : F ⊆ H) (ht : tau F = tau H) (v : AllAvail H) :
    verts H ⊆ verts F ∧ AllAvail F := by
  have vv : ∀ x ∈ verts H, Available F x := by
    intro x hx
    obtain ⟨T,hT,hxT⟩ := v x hx
    exact ⟨T,⟨fun e he => hT.1 _ (hf he),hT.2.trans ht.symm⟩,hxT⟩
  refine ⟨?_,fun x hx => vv x (verts_mono hf hx)⟩
  intro x hx
  obtain ⟨T,hT,hxT⟩ := vv x hx
  exact minimum_support hT hxT

theorem restrict_min {T : link} (hv : Disjoint (verts A) (verts B))
    (h : IsTauSet (A ∪ B) T) (eq : tau A + tau B = tau (A ∪ B)) :
    IsTauSet A (T ∩ verts A) := by
  have hA : IsTransversal A (T ∩ verts A) := by
    intro e he
    obtain ⟨z,hz⟩ := h.1 e (Finset.mem_union_left _ he)
    obtain ⟨hz,hzt⟩ := Finset.mem_inter.mp hz
    exact ⟨z,Finset.mem_inter.mpr ⟨hz,Finset.mem_inter.mpr ⟨hzt,mem_verts_of_mem he hz⟩⟩⟩
  have hB : IsTransversal B (T \ verts A) := by
    intro e he
    obtain ⟨z,hz⟩ := h.1 e (Finset.mem_union_right _ he)
    obtain ⟨hz,hzt⟩ := Finset.mem_inter.mp hz
    exact ⟨z,Finset.mem_inter.mpr ⟨hz,Finset.mem_sdiff.mpr
      ⟨hzt,Finset.disjoint_left.mp hv.symm (mem_verts_of_mem he hz)⟩⟩⟩
  have := tau_le_card hA
  have := tau_le_card hB
  have := Finset.card_sdiff_add_card_inter T (verts A)
  have := h.2
  exact ⟨hA,by omega⟩

theorem avail_left (ha : InA (A ∪ B)) (hv : Disjoint (verts A) (verts B))
    (v : AllAvail (A ∪ B)) : AllAvail A := by
  have ht := tau_union_of_disjoint (ha.mono Finset.subset_union_left).edges_nonempty
    (ha.mono Finset.subset_union_right).edges_nonempty hv
  intro x hx
  obtain ⟨T,hT,hxT⟩ := v x (verts_mono Finset.subset_union_left hx)
  have h := restrict_min hv hT ht.symm
  exact ⟨_,h,Finset.mem_inter.mpr ⟨hxT,hx⟩⟩

theorem inactive_cost (ha : InA (A ∪ B)) (hc : Connected (A ∪ B))
    (hb : Sufficient (A ∪ B) b) (hna : A.Nonempty) (hnb : B.Nonempty)
    (hd : Disjoint A B) (hi : verts A ∩ verts B = {p})
    (hp : ¬ Available A p) (ih : SplitBelow (A ∪ B)) : SplitRule (A ∪ B) b := by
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
  have hu := lost_mark_cost ha hf ht hk b
  have he := cost_change ha hf b
  rw [ht] at he
  obtain ⟨hn,hs⟩ := ih F hstrict _ (hb.remark hf)
  refine ⟨by omega, ?_⟩
  intro hsmall
  have hverts : verts F = verts (A ∪ B) := by
    rcases hsmall with h|h
    · have h0 : (verts (A ∪ B) \ verts F).card = 0 := by omega
      exact Finset.Subset.antisymm (verts_mono hf)
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
    exact Finset.Subset.antisymm (verts_mono hf) (preserve_all hf ht h.2).1
  have ok : Splittable F (remark (A ∪ B) F b) := by
    rcases hsmall with h|⟨h,v⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨by omega,(preserve_all hf ht v).2⟩
  obtain ⟨G,hg⟩ := hs ok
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
    · have hsub : e ⊆ ({p} : link) := by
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

theorem at_cut (ha : InA (A ∪ B)) (hc : Connected (A ∪ B))
    (hb : Sufficient (A ∪ B) b) (hna : A.Nonempty) (hnb : B.Nonempty)
    (hd : Disjoint A B) (hi : verts A ∩ verts B = {p})
    (ih : SplitBelow (A ∪ B)) : SplitRule (A ∪ B) b := by
  have hb' : Sufficient (B ∪ A) b := by rw [Finset.union_comm]; exact hb
  have hi' : verts B ∩ verts A = {p} := (Finset.inter_comm _ _).trans hi
  by_cases hpa : Available A p
  · by_cases hpb : Available B p
    · have heA := (ih _ (strict_left_union hnb hd) _ (hb.branch hi)).1
      have heB := (ih _ (strict_right_union hna hd) _ (hb'.branch hi')).1
      have he := cost_active hd hi hpa hpb b
      exact ⟨by omega, fun h => by unfold Splittable at h; omega⟩
    rw [Finset.union_comm] at ha hc ih ⊢
    exact inactive_cost ha hc hb' hnb hna hd.symm hi' hpb ih
  exact inactive_cost ha hc hb hna hnb hd hi hpa ih

theorem separate (ha : InA (A ∪ B))
    (hb : Sufficient (A ∪ B) b) (hna : A.Nonempty) (hnb : B.Nonempty)
    (hd : Disjoint A B) (hv : Disjoint (verts A) (verts B))
    (ih : SplitBelow (A ∪ B)) : SplitRule (A ∪ B) b := by
  have hb' : Sufficient (B ∪ A) b := by rw [Finset.union_comm]; exact hb
  obtain ⟨heA, hf⟩ := ih _ (strict_left_union hnb hd) _ (hb.disjoint_left hv)
  obtain ⟨heB, hg⟩ := ih _ (strict_right_union hna hd) _ (hb'.disjoint_left hv.symm)
  have he := cost_union ha hd hv b
  refine ⟨by omega, fun h => ?_⟩
  have ea : Splittable A (restrictMarks A b) := by
    rcases h with h|⟨h,v⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨by omega,avail_left ha hv v⟩
  have eb : Splittable B (restrictMarks B b) := by
    rcases h with h|⟨h,v⟩
    · exact Or.inl (by omega)
    rw [Finset.union_comm] at v ha
    exact Or.inr ⟨by omega,avail_left ha hv.symm v⟩
  obtain ⟨F,hf⟩ := hf ea
  obtain ⟨G,hg⟩ := hg eb
  exact ⟨F ∪ G, hf.disjoint_union hg ha hb hna hnb hd hv⟩

theorem Prior.splitBound (he : Prior M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card ≤ M) (hm' : CutFree H → H.card < M) : SplitRule H b := by
  refine Finset.strongInductionOn (p := fun K => Allowed K → K.card ≤ M →
    (CutFree K → K.card < M) → ∀ (d : ℝ → ℕ), Sufficient K d → SplitRule K d)
    H ?_ ha hm hm' b hb
  intro K ih ha hm hm' b hb
  have ih' : SplitBelow K := by
    intro F hf d hd
    have hlt := Finset.card_lt_card hf
    exact ih F hf (ha.mono hf.1) (by omega) (fun _ => by omega) d hd
  rcases K.eq_empty_or_nonempty with h0|hne
  · subst K
    exact ⟨by simp [cost,weight,tau_empty,verts],
      fun _ => ⟨∅, Splits.self ha.inA hb (Or.inr rfl)⟩⟩
  by_cases hc : Connected K
  · by_cases hf : CutFree K
    · have hu := he K ha hf (hm' hf)
      exact ⟨hu.trans (val_le_cost ha.inA hc hb), fun _ => ⟨K, Splits.self ha.inA hb (Or.inl hf)⟩⟩
    have hn : ¬ ∀ A B : sys, A.Nonempty → B.Nonempty → Disjoint A B →
        A ∪ B = K → 2 ≤ (verts A ∩ verts B).card := fun h => hf ⟨hne,h⟩
    push Not at hn
    obtain ⟨A, B, hna, hnb, hd, hu, hcut⟩ := hn
    have hp := hc.2 A B hna hnb hd hu
    obtain ⟨p, hpi⟩ := Finset.card_eq_one.mp
      (show (verts A ∩ verts B).card = 1 by omega)
    subst K
    exact at_cut ha.inA hc hb hna hnb hd hpi ih'
  have hn : ¬ ∀ A B : sys, A.Nonempty → B.Nonempty → Disjoint A B →
      A ∪ B = K → 1 ≤ (verts A ∩ verts B).card := fun h => hc ⟨hne,h⟩
  push Not at hn
  obtain ⟨A, B, hna, hnb, hd, hu, hcut⟩ := hn
  have hv := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp (show (verts A ∩ verts B).card = 0 by omega))
  subst K
  exact separate ha.inA hb hna hnb hd hv ih'

theorem Prior.nonneg (he : Prior M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card < M) : 0 ≤ cost H b :=
  (he.splitBound ha hb hm.le (fun _ => hm)).1


theorem Prior.splits (he : Prior M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card < M) (hx : cost H b ≤ 204) : ∃ F, Splits H b F :=
  (he.splitBound ha hb hm.le (fun _ => hm)).2 (Or.inl hx)

theorem Prior.all_splits (he : Prior M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card < M) (hx : cost H b ≤ 404) (av : AllAvail H) : ∃ F, Splits H b F :=
  (he.splitBound ha hb hm.le (fun _ => hm)).2 (Or.inr ⟨hx,av⟩)

theorem Prior.splits_of_cut (he : Prior M) (ha : Allowed H)
    (hb : Sufficient H b) (hm : H.card ≤ M) (hc : ¬ CutFree H) (hx : cost H b ≤ 204) :
    ∃ F, Splits H b F :=
  (he.splitBound ha hb hm (fun h => (hc h).elim)).2 (Or.inl hx)

theorem Prior.duplicate (he : Prior M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card < M) (hx : cost H b ≤ 249) (hp : p ∈ verts H) (h2 : 2 ≤ b p) :
    ∃ F, Splits H b F := by
  let d := fun x => if 0 < b x then 1 else 0
  have hw : weight H d < weight H b := by
    apply Finset.sum_lt_sum _ ⟨p,hp,?_⟩
    · intro x _
      unfold d
      split <;> omega
    · unfold d
      split <;> omega
  have hc : cost H d ≤ 204 := by rw [cost_eq] at hx ⊢; omega
  obtain ⟨F,s⟩ := he.splits ha hb.once hm hc
  refine ⟨F,s.sub,s.verts_eq,s.tau_eq,s.free,s.crosses,hb.remark s.sub,?_,?_⟩
  · exact (excess_remark_le_iff ha.inA s.sub s.verts_eq s.tau_eq b).mpr
      ((excess_remark_le_iff ha.inA s.sub s.verts_eq s.tau_eq d).mp s.excess_le)
  intro hn C hC
  obtain ⟨x,hx,h,h'⟩ := s.separates hn C hC
  exact ⟨_,hx,by split at h <;> omega,h'⟩

#print axioms Prior.splitBound
#print axioms Prior.duplicate
end PA757.Review.Psi
