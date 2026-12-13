module

public import AtMostFrame

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Section 7. Adjoining an edge through a leaf and two unavailable anchors.
-/

@[expose] public section

open E757
namespace PA757.AtMost

variable {α : Type*} [DecidableEq α] {H F A : System α} {M : ℕ}
    {d p q r s x y : α} {e f g : Finset α} {b : α → ℕ}

theorem move_weight (hd : d ∈ verts F) (hp : p ∈ verts F) (hq : q ∈ verts F)
    (pq : p ≠ q) (dp : d ≠ p) (dq : d ≠ q) (mp : 0 < b p) (mq : 0 < b q) :
    weight F (moveMarks b {p,q} d) + 2 ≤ weight F b + 1 := by
  have sub : ({p,q} : Finset α) ⊆ verts F :=
    Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
  have h : (∑ t ∈ verts F, (moveMarks b {p,q} d t + if t ∈ ({p,q} : Finset α) then 1 else 0))
      ≤ ∑ t ∈ verts F, (b t + if t = d then 1 else 0) := by
    apply Finset.sum_le_sum
    intro t ht
    by_cases td : t = d
    · subst t
      simp [moveMarks,dp,dq]
    by_cases tp : t = p
    · subst t
      simp [moveMarks,td]
      omega
    by_cases tq : t = q
    · subst t
      simp [moveMarks,td]
      omega
    simp [moveMarks,td,tp,tq]
  rw [Finset.sum_add_distrib,← Finset.card_filter,Finset.sum_add_distrib] at h
  have hh : ((verts F).filter (· ∈ ({p,q} : Finset α))) = {p,q} := by
    ext t
    exact Finset.mem_filter.trans ⟨And.right,fun hm => ⟨sub hm,hm⟩⟩
  rw [hh,Finset.card_pair pq,Finset.sum_ite_eq' _ d,ite_eq_left hd] at h
  exact h

theorem mark_through_leaf (hs : Sufficient F b) (hc : Connected F)
    (he : e ∉ F) (hd : d ∈ e) (dd : deg F d = 1)
    (hp : p ∈ e) (hpF : p ∈ verts F) (dp : d ≠ p) (hq : q ∈ e)
    (hx : x ∈ verts F) (xd : x ≠ d) (xp : x ≠ p) (xq : x ≠ q) (mx : 0 < b x) :
    Sufficient (insert e F) (moveMarks b {p,q} d) := by
  refine ⟨?_,?_⟩
  · intro t ht
    have nt : t ∉ verts F := fun hv => ht (verts_mono (Finset.subset_insert _ _) hv)
    have td : t ≠ d := fun eq =>
      ht (mem_verts_of_mem (Finset.mem_insert_self _ _) (eq.symm ▸ hd))
    simp [moveMarks,td,hs.1 t nt]
  intro A ha hn
  by_cases hea : e ∈ A
  · apply Finset.one_lt_card.mpr
    refine ⟨d,Finset.mem_filter.mpr
      ⟨mem_verts_of_mem hea hd,Or.inl (by simp [moveMarks])⟩,?_⟩
    let B := insert e F \ A
    have hb : B ⊆ F := by
      intro f hf
      obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hf
      exact (Finset.mem_insert.mp hm).resolve_left (fun h => hn (h.symm ▸ hea))
    have hdj : Disjoint A B :=
      Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi
    have hu : A ∪ B = insert e F :=
      (Finset.union_comm _ _).trans (Finset.sdiff_union_of_subset ha)
    have hu' : A.erase e ∪ B = F := by
      have h' := congrArg (fun S : System α => S.erase e) hu
      have hne : e ∉ B := fun h => he (hb h)
      simpa only [Finset.erase_union_distrib,Finset.erase_eq_of_notMem hne,
        Finset.erase_insert he] using h'
    rcases B.eq_empty_or_nonempty with hb0|hb1
    · rw [hb0,Finset.union_empty] at hu'
      have hfa : F ⊆ A := hu' ▸ Finset.erase_subset _ _
      refine ⟨x,Finset.mem_filter.mpr ⟨verts_mono hfa hx,Or.inl ?_⟩,xd.symm⟩
      simpa [moveMarks,xd,xp,xq] using mx
    rcases (A.erase e).eq_empty_or_nonempty with ha0|ha1
    · rw [ha0,Finset.empty_union] at hu'
      exact ⟨p,Finset.mem_filter.mpr
        ⟨mem_verts_of_mem hea hp,Or.inr (show p ∈ verts B by rw [hu']; exact hpF)⟩,dp⟩
    obtain ⟨t,ht⟩ := Finset.card_pos.mp
      (hc.2 _ _ ha1 hb1 (hdj.mono_left (Finset.erase_subset _ _)) hu')
    obtain ⟨hta,htb⟩ := Finset.mem_inter.mp ht
    refine ⟨t,Finset.mem_filter.mpr
      ⟨verts_mono (Finset.erase_subset _ _) hta,Or.inr htb⟩,?_⟩
    rintro rfl
    obtain ⟨f,hf,hdf⟩ := in_verts_iff.mp hta
    obtain ⟨g,hg,hdg⟩ := in_verts_iff.mp htb
    have hfF : f ∈ F := hu' ▸ Finset.mem_union_left _ hf
    have eq := leaf_only dd hfF hdf (hb hg) hdg
    exact Finset.disjoint_left.mp hdj (Finset.mem_of_mem_erase hf) (eq ▸ hg)
  have haF : A ⊆ F := by
    intro f hf
    exact (Finset.mem_insert.mp (ha hf)).resolve_left (fun eq => hea (eq ▸ hf))
  apply (hs.2 A haF hn).trans
  apply Finset.card_le_card
  intro t ht
  obtain ⟨ht,hm⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨ht,?_⟩
  rcases hm with hm|hm
  · by_cases hte : t ∈ e
    · exact Or.inr (mem_verts_of_mem
        (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hea⟩) hte)
    have td : t ≠ d := fun eq => hte (eq.symm ▸ hd)
    have tp : t ≠ p := fun eq => hte (eq.symm ▸ hp)
    have tq : t ≠ q := fun eq => hte (eq.symm ▸ hq)
    exact Or.inl (by simpa [moveMarks,td,tp,tq] using hm)
  exact Or.inr (verts_mono (Finset.sdiff_subset_sdiff (Finset.subset_insert e F)
    (Finset.Subset.refl A)) hm)

theorem add_leaf_forces (he : Earlier α M) (ha : Allowed F) (hc : Connected F)
    (hs : Sufficient F b) (hm : F.card + 2 ≤ M) (hu : Excess F b ≤ 26)
    (hd : d ∈ verts F) (dd : deg F d = 1) (ud : ¬ Available F d)
    (hp : p ∈ verts F) (hq : q ∈ verts F) (pq : p ≠ q) (dp : d ≠ p) (dq : d ≠ q)
    (mp : 0 < b p) (mq : 0 < b q) (lp : deg F p ≤ 2) (lq : deg F q ≤ 2)
    (up : ¬ Available F p) (uq : ¬ Available F q)
    (hx : x ∈ verts F) (xd : x ≠ d) (xp : x ≠ p) (xq : x ≠ q) (mx : 0 < b x)
    (sep : ∀ e ∈ F, (p ∈ e → q ∉ e) ∧ (d ∈ e → p ∉ e ∧ q ∉ e)) :
    ¬ F7Free (insert {p,q,d} F) := by
  let e : Finset α := {p,q,d}
  have h3 : e.card = 3 := Finset.card_eq_three.mpr ⟨p,q,d,pq,dp.symm,dq.symm,rfl⟩
  have heF : e ∉ F := fun he => (sep e he).1 (by simp [e]) (by simp [e])
  have hlin : IsL3 (insert e F) := by
    apply IsL3_insert ha.inA.1 h3
    intro f hf
    obtain ⟨n1,n2⟩ := sep f hf
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := Finset.mem_inter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_inter.mp hj
    simp only [e,Finset.mem_insert,Finset.mem_singleton] at hi' hj'
    rcases hi' with rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl <;> first | rfl | tauto
  intro hn
  have ha' : InA (insert e F) := ⟨hlin,hn⟩
  have heV : e ⊆ verts F :=
    Finset.insert_subset_iff.mpr ⟨hp,Finset.insert_subset_iff.mpr
      ⟨hq,Finset.singleton_subset_iff.mpr hd⟩⟩
  have verts_eq : verts (insert e F) = verts F := by
    rw [verts_insert, Finset.union_eq_right.mpr heV]
  have hc' : Connected (insert e F) := Linked.grow hc heF
    (Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨by simp [e],hp⟩⟩)
  have hsub : Subcubic (insert e F) := by
    intro t
    rw [deg_insert_fresh heF]
    split
    next ht =>
      simp only [e,Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> omega
    next => simpa using ha.subcubic t
  have hnon : Noncubic (insert e F) := by
    refine ⟨d,verts_eq.symm ▸ hd,?_⟩
    rw [deg_insert_fresh heF]
    split <;> omega
  have had := Allowed.of_connected ha' hsub hnon hc'
  have hs' := mark_through_leaf hs hc heF (by simp [e]) dd (by simp [e]) hp dp
    (show q ∈ e by simp [e]) hx xd xp xq mx
  have count := Finset.card_insert_of_notMem heF
  have e0 := he.excess_nonneg had hs' (by omega)
  have ht : tau F < tau (insert e F) := by
    obtain ⟨T,hT,-⟩ := exists_tauSet ha'.edges_nonempty
    have cov : IsTransversal F T := fun f hf => hT.1 f (Finset.mem_insert_of_mem hf)
    obtain ⟨t,ht⟩ := hT.1 _ (Finset.mem_insert_self _ _)
    obtain ⟨hte,htT⟩ := Finset.mem_inter.mp ht
    by_contra! hle
    have hav : Available F t := ⟨T,⟨cov,le_antisymm (hT.2.trans_le hle)
      (tau_le_card cov)⟩,htT⟩
    simp only [e,Finset.mem_insert, Finset.mem_singleton] at hte
    rcases hte with rfl|rfl|rfl
    · exact up hav
    · exact uq hav
    exact ud hav
  have hw := move_weight hd hp hq pq dp dq mp mq
  rw [Excess_eq] at e0 hu
  unfold U weight at e0 hu
  unfold weight at hw
  rw [verts_eq,hc'.ncomp_eq_one ha'] at e0
  rw [hc.ncomp_eq_one ha.inA] at hu
  omega

end PA757.AtMost
