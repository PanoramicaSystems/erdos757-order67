module

public import LowAPI

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Adding an edge with a fresh leaf, including cut and anchor accounting.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H A B : System α} {e : Finset α}
    {p q w x : α} {k : ℕ} {b b' : α → ℕ}

theorem deg_insert_fresh (he : e ∉ H) (x : α) :
    deg (insert e H) x = deg H x + if x ∈ e then 1 else 0 := by
  unfold deg
  rw [Finset.filter_insert]
  by_cases hx : x ∈ e
  · have hn : e ∉ H.filter (x ∈ ·) := by simp [he]
    rw [ite_eq_left hx, Finset.card_insert_of_notMem hn, ite_eq_left hx]
  · simp [hx]

theorem fresh_notMem (hw : w ∉ verts H) (hwe : w ∈ e) : e ∉ H :=
  fun he => hw (mem_verts_of_mem he hwe)

theorem deg_fresh_leaf (hw : w ∉ verts H) (hwe : w ∈ e) : deg (insert e H) w = 1 := by
  have h0 : ¬ 0 < deg H w := fun h => hw (mem_verts_of_deg_pos h)
  rw [deg_insert_fresh (fresh_notMem hw hwe), ite_eq_left hwe]
  omega

/-- Any subsystem using an added fresh leaf is automatically noncubic. -/
theorem Allowed.add_leaf (ha : Allowed H) (hw : w ∉ verts H) (hwe : w ∈ e)
    (hl : IsL3 (insert e H)) (hd : ∀ x ∈ e, deg H x ≤ 2) : Allowed (insert e H) := by
  refine ⟨⟨hl, F7Free_insert_of_fresh ha.inA.2 hwe hw⟩, ?_, ?_⟩
  · intro x
    rw [deg_insert_fresh (fresh_notMem hw hwe)]
    split
    next hx => have := hd x hx; omega
    next => simpa using ha.subcubic x
  · intro F hf hne
    by_cases he : e ∈ F
    · refine ⟨w, mem_verts_of_mem he hwe, ?_⟩
      have := deg_mono hf w
      rw [deg_fresh_leaf hw hwe] at this
      omega
    · apply ha.noncubic F _ hne
      intro f hf'
      exact (Finset.mem_insert.mp (hf hf')).resolve_left (fun h => he (h ▸ hf'))

theorem add_leaf_verts (hp : p ∈ verts H) (hq : q ∈ verts H) (w : α) :
    verts (insert {p,q,w} H) = insert w (verts H) := by
  rw [verts_insert]
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((rfl|rfl|rfl)|h)
    · exact Or.inr hp
    · exact Or.inr hq
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (rfl|h)
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr h

theorem Allowed.add_fresh (ha : Allowed H) (hp : p ∈ verts H) (hq : q ∈ verts H)
    (hw : w ∉ verts H) (hpq : p ≠ q) (hn : ¬ (adjGraph H).Adj p q)
    (dp : deg H p ≤ 2) (dq : deg H q ≤ 2) : Allowed (insert {p,q,w} H) := by
  apply ha.add_leaf hw (by simp)
  · have hpw : p ≠ w := fun h => hw (h ▸ hp)
    have hqw : q ≠ w := fun h => hw (h ▸ hq)
    apply IsL3_insert ha.inA.1
    · rw [Finset.card_insert_of_notMem (by simp [hpq,hpw]), Finset.card_pair hqw]
    intro e he
    have hwe : w ∉ e := fun h => hw (mem_verts_of_mem he h)
    have hne : p ∈ e → q ∈ e → False :=
      fun a b => hn (adj_iff_incident.mpr ⟨hpq, e, he, a, b⟩)
    rw [Finset.card_le_one]
    intro x hx y hy
    obtain ⟨hxe, hxt⟩ := Finset.mem_inter.mp hx
    obtain ⟨hye, hyt⟩ := Finset.mem_inter.mp hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxt hyt
    rcases hxt with rfl|rfl|rfl <;> rcases hyt with rfl|rfl|rfl
    all_goals first
      | rfl
      | exact (hwe (by assumption)).elim
      | exact (hne (by assumption) (by assumption)).elim
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact dp
    · exact dq
    · have h0 : ¬ 0 < deg H x := fun h => hw (mem_verts_of_deg_pos h)
      omega

private theorem Linked.grow_side (hc : Linked H k) (he : e ∉ H)
    (hmeet : k ≤ (e ∩ verts H).card) (hb : B.Nonempty) (hd : Disjoint A B)
    (hu : A ∪ B = insert e H) (hea : e ∈ A) :
    k ≤ (verts A ∩ verts B).card := by
  have heb : e ∉ B := Finset.disjoint_left.mp hd hea
  have hp : A.erase e ∪ B = H := by
    have h := congrArg (fun S : System α => S.erase e) hu
    simpa only [Finset.erase_union_distrib, Finset.erase_eq_of_notMem heb,
      Finset.erase_insert he] using h
  rcases (A.erase e).eq_empty_or_nonempty with h0|hne
  · rw [h0, Finset.empty_union] at hp
    rw [hp]
    exact hmeet.trans (Finset.card_le_card (Finset.inter_subset_inter
      (fun _ hx => mem_verts_of_mem hea hx) (Finset.Subset.refl _)))
  · have hs := hc.2 _ _ hne hb (hd.mono_left (Finset.erase_subset e A)) hp
    exact hs.trans (Finset.card_le_card (Finset.inter_subset_inter
      (verts_mono (Finset.erase_subset _ _)) (Finset.Subset.refl _)))

theorem Linked.grow (hc : Linked H k) (he : e ∉ H) (hmeet : k ≤ (e ∩ verts H).card) :
    Linked (insert e H) k := by
  refine ⟨Finset.insert_nonempty _ _, ?_⟩
  intro A B ha hb hd hu
  have hh : e ∈ A ∪ B := hu.symm ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_union.mp hh with h|h
  · exact hc.grow_side he hmeet hb hd hu h
  · rw [Finset.inter_comm]
    exact hc.grow_side he hmeet ha hd.symm ((Finset.union_comm _ _).trans hu) h

theorem CutFree.add_fresh (hc : CutFree H) (hp : p ∈ verts H) (hq : q ∈ verts H)
    (hw : w ∉ verts H) (hpq : p ≠ q) : CutFree (insert {p,q,w} H) := by
  refine Linked.grow hc (fresh_notMem hw (by simp)) ?_
  exact Finset.one_lt_card.mpr ⟨p, Finset.mem_inter.mpr ⟨by simp, hp⟩,
    q, Finset.mem_inter.mpr ⟨by simp, hq⟩, hpq⟩

theorem Connected.add_fresh (hc : Connected H) (hp : p ∈ verts H)
    (hw : w ∉ verts H) (q : α) : Connected (insert {p,q,w} H) := by
  refine Linked.grow hc (fresh_notMem hw (by simp)) ?_
  exact Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨by simp, hp⟩⟩


/-- Marks consumed by the new edge become contacts with the complementary
edges of every old subfamily. A subfamily containing the new edge has the
fresh mark and a second point supplied by connectedness, or by the global
remaining mark in the full-system case. -/
theorem Sufficient.add_fresh (hs : Sufficient H b) (hc : Connected (insert e H))
    (hw : w ∉ verts H) (hwe : w ∈ e)
    (h0 : ∀ x, x ∉ verts (insert e H) → b' x = 0)
    (hm : 0 < b' w) (hr : ∃ x ∈ verts H, 0 < b' x)
    (hk : ∀ x, 0 < b x → x ∉ e → 0 < b' x) : Sufficient (insert e H) b' := by
  refine ⟨h0, ?_⟩
  intro A ha hne
  by_cases hea : e ∈ A
  · apply Finset.one_lt_card.mpr
    refine ⟨w, Finset.mem_filter.mpr ⟨mem_verts_of_mem hea hwe, Or.inl hm⟩, ?_⟩
    rcases (insert e H \ A).eq_empty_or_nonempty with hnil|hpos
    · have hsrc : H ⊆ A :=
        Finset.Subset.trans (Finset.subset_insert e H) (Finset.sdiff_eq_empty_iff_subset.mp hnil)
      obtain ⟨x,hx,hb⟩ := hr
      exact ⟨x, Finset.mem_filter.mpr ⟨verts_mono hsrc hx, Or.inl hb⟩, fun h => hw (h.symm ▸ hx)⟩
    · have hd : Disjoint A (insert e H \ A) := by
        exact Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi
      have hu : A ∪ (insert e H \ A) = insert e H :=
        (Finset.union_comm _ _).trans (Finset.sdiff_union_of_subset ha)
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (hc.2 _ _ hne hpos hd hu)
      obtain ⟨hxa,hxb⟩ := Finset.mem_inter.mp hx
      have hb : insert e H \ A ⊆ H := by
        intro f hf
        obtain ⟨hm',hne'⟩ := Finset.mem_sdiff.mp hf
        exact (Finset.mem_insert.mp hm').resolve_left (fun h => hne' (h.symm ▸ hea))
      have hxH := verts_mono hb hxb
      exact ⟨x, Finset.mem_filter.mpr ⟨hxa, Or.inr hxb⟩, fun h => hw (h.symm ▸ hxH)⟩
  · have haH : A ⊆ H := by
      intro f hf
      exact (Finset.mem_insert.mp (ha hf)).resolve_left (fun h => hea (h ▸ hf))
    apply (hs.2 A haH hne).trans
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx,hm'⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨hx, ?_⟩
    rcases hm' with hm'|hm'
    · by_cases hxe : x ∈ e
      · exact Or.inr (mem_verts_of_mem
          (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hea⟩) hxe)
      · exact Or.inl (hk x hm' hxe)
    · apply Or.inr
      exact verts_mono (Finset.sdiff_subset_sdiff (Finset.subset_insert e H)
        (Finset.Subset.refl A)) hm'

/-- Consume one mark at each point of P and mark the new point w once. -/
def moveMarks (b : α → ℕ) (P : Finset α) (w : α) : α → ℕ :=
  fun x => if x = w then 1 else b x - if x ∈ P then 1 else 0

variable {P : Finset α}

theorem Sufficient.move (hs : Sufficient H b) (hc : Connected (insert e H))
    (hw : w ∉ verts H) (hwe : w ∈ e) (hP : P ⊆ e)
    (hr : ∃ x ∈ verts H, x ∉ P ∧ 0 < b x) :
    Sufficient (insert e H) (moveMarks b P w) := by
  apply hs.add_fresh hc hw hwe
  · intro x hx
    have hxH : x ∉ verts H := fun h => hx (verts_mono (Finset.subset_insert _ _) h)
    have hxw : x ≠ w := fun h =>
      hx (mem_verts_of_mem (Finset.mem_insert_self e H) (h.symm ▸ hwe))
    simp [moveMarks, hxw, hs.1 x hxH]
  · simp [moveMarks]
  · obtain ⟨x,hx,hn,hb⟩ := hr
    have hxw : x ≠ w := fun h => hw (h ▸ hx)
    exact ⟨x,hx,by simpa [moveMarks,hxw,hn] using hb⟩
  · intro x hb hne
    have hxw : x ≠ w := fun h => hne (h.symm ▸ hwe)
    have hn : x ∉ P := fun h => hne (hP h)
    simpa [moveMarks,hxw,hn] using hb

theorem weight_move (hp : p ∈ verts H) (hq : q ∈ verts H) (hw : w ∉ verts H)
    (hP : P ⊆ verts H) (hb : ∀ x ∈ P, 0 < b x) :
    weight (insert {p,q,w} H) (moveMarks b P w) + P.card = weight H b + 1 := by
  have he : (∑ x ∈ verts H, (moveMarks b P w x + (if x ∈ P then 1 else 0))) =
      ∑ x ∈ verts H, b x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxw : x ≠ w := fun h => hw (h ▸ hx)
    by_cases h : x ∈ P
    · have := hb x h
      simp [moveMarks,hxw,h]
      omega
    · simp [moveMarks,hxw,h]
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at he
  have hfe : ((verts H).filter (· ∈ P)) = P := by
    ext x
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨hP h,h⟩⟩
  rw [hfe] at he
  rw [weight, add_leaf_verts hp hq, Finset.sum_insert hw, weight]
  have : moveMarks b P w w = 1 := by simp [moveMarks]
  omega

end PA757
