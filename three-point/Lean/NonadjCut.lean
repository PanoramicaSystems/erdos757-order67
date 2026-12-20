import SmallCut

/-!
If an edge split has two shared points and no triple containing them,
the nonadjacent-pair property at slack one improves the split bound by
one further unit. This file treats that property as an explicit input.
-/

namespace Descent
open Liu757 OpenProblemsLab.HY

variable {A B : Family ℕ}

private theorem no_shared_min {x : ℕ} (cost : τ (A ∪ B) = τ A + τ B)
    (a : Available A x) (b : Available B x) : False := by
  obtain ⟨T,ht,xt⟩ := a
  obtain ⟨U,hu,xu⟩ := b
  have h := tau_le (ht.1.union hu.1)
  have pop := Finset.card_pos.mpr (show (T ∩ U).Nonempty from
    ⟨x,Finset.mem_inter.mpr ⟨xt,xu⟩⟩)
  have eq := Finset.card_union_add_card_inter T U
  rw [ht.2,hu.2] at eq
  omega

/-- At slack at most seven, deleting an unavailable point leaves at
most three units of slack. A nonadjacent point retains its support and
therefore belongs to some minimum of the remainder. -/
theorem nonadj_pay
    (bd : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
    {E : Family ℕ} {x y : ℕ} (q : InQ E) (hx : x ∈ verts E) (hy : y ∈ verts E)
    (nc : ∀ e ∈ E, x ∈ e → y ∉ e) (bx : ¬ Available E x)
    (ht : 3 * (verts E).card + E.card ≤ 9 * τ E + 7) :
    ∃ T : Finset ℕ, IsTransversal E T ∧ T.card ≤ τ E + 1 ∧ x ∈ T ∧ y ∈ T := by
  have sub := Finset.singleton_subset_iff.mpr hx
  have hd := q.mono (del_subset E {x})
  have cost := unavailable_drop_eq q.clean bx
  have hm := del_lt sub (Finset.singleton_nonempty x)
  have hv := verts_del_card sub
  rw [Finset.card_singleton] at hv
  have ry : y ∈ verts (del E {x}) := by
    obtain ⟨e,he,hye⟩ := mem_verts.mp hy
    have hnx : x ∉ e := fun h => nc e he h hye
    exact mem_verts.mpr ⟨e,mem_del.mpr ⟨he,by simpa using hnx⟩,hye⟩
  have ay : Available (del E {x}) y := by
    by_contra hny
    have hbad := one_bad bd hd ry hny
    omega
  obtain ⟨T,hT,hyt⟩ := ay
  refine ⟨T ∪ {x},hT.1.of_del,?_,Finset.mem_union_right _ (Finset.mem_singleton_self x),
    Finset.mem_union_left _ hyt⟩
  exact (Finset.card_union_le T {x}).trans_eq (by rw [Finset.card_singleton,hT.2,cost])

variable (bd : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
    (p4 : PropFour ℕ)
    (pe : ∀ {E : Family ℕ} {x y : ℕ}, InQ E →
      3 * (verts E).card + E.card = 9 * τ E + 1 →
      x ∈ verts E → y ∈ verts E → x ≠ y →
      (∀ e ∈ E, x ∈ e → y ∉ e) → Compatible E x y)

include bd p4 pe

private theorem nonadj_oriented {x y : ℕ} (qa : InQ A) (qb : InQ B)
    (cost : τ (A ∪ B) = τ A + τ B)
    (budget : 3 * (verts A).card + A.card + (3 * (verts B).card + B.card) ≤
      9 * τ A + 9 * τ B + 7)
    (xa : x ∈ verts A) (xb : x ∈ verts B) (ya : y ∈ verts A) (yb : y ∈ verts B)
    (ne : x ≠ y) (nca : ∀ e ∈ A, x ∈ e → y ∉ e) (ncb : ∀ e ∈ B, x ∈ e → y ∉ e)
    (bad : ¬ Available A x) : False := by
  have sa := one_bad bd qa xa bad
  have sb := bd qb
  have badY : ¬ Available A y := by
    intro ay
    have sb' := one_bad bd qb yb (no_shared_min cost ay)
    omega
  have sa' := two_bad bd p4 qa xa ya ne bad badY
  obtain ⟨T,ht,ct,xt,yt⟩ := nonadj_pay bd qa xa ya nca bad (by omega)
  have pair : Compatible B x y := by
    by_cases tight : 3 * (verts B).card + B.card ≤ 9 * τ B
    · exact tight_pair bd p4 qb tight x xb y yb
    exact pe qb (by omega) xb yb ne ncb
  obtain ⟨U,hu,xu,yu⟩ := pair
  have h := tau_le (ht.union hu.1)
  have sub : ({x,y} : Finset ℕ) ⊆ T ∩ U := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact Finset.mem_inter.mpr ⟨xt,xu⟩
    · exact Finset.mem_inter.mpr ⟨yt,yu⟩
  have sz := Finset.card_le_card sub
  rw [Finset.card_pair ne] at sz
  have ce := Finset.card_union_add_card_inter T U
  rw [hu.2] at ce
  omega

/-- The split estimate depends on compatibility for nonadjacent pairs
at slack one, as well as the two Liu inputs. -/
theorem split_nonadj_from {A B : Family ℕ} {x y : ℕ} (q : InQ (A ∪ B)) (d : Disjoint A B)
    (xy : verts A ∩ verts B = {x,y}) (ne : x ≠ y)
    (nc : ∀ e ∈ A ∪ B, x ∈ e → y ∉ e) :
    9 * τ (A ∪ B) + 2 ≤ 3 * (verts (A ∪ B)).card + (A ∪ B).card := by
  by_contra! le
  have qa : InQ A := q.mono Finset.subset_union_left
  have qb : InQ B := q.mono Finset.subset_union_right
  have sa := bd qa
  have sb := bd qb
  have cap := tau_union_le qa.clean qb.clean
  have eq := Finset.card_union_add_card_inter (verts A) (verts B)
  rw [xy,Finset.card_pair ne] at eq
  rw [verts_union,Finset.card_union_of_disjoint d] at le
  have cost : τ (A ∪ B) = τ A + τ B := by omega
  have nca : ∀ e ∈ A, x ∈ e → y ∉ e := fun e he => nc e (Finset.mem_union_left _ he)
  have ncb : ∀ e ∈ B, x ∈ e → y ∉ e := fun e he => nc e (Finset.mem_union_right _ he)
  obtain ⟨xa,xb⟩ := Finset.mem_inter.mp (show x ∈ verts A ∩ verts B by rw [xy]; simp)
  obtain ⟨ya,yb⟩ := Finset.mem_inter.mp (show y ∈ verts A ∩ verts B by rw [xy]; simp)
  by_cases a : Available A x
  · have ab := no_shared_min cost a
    rw [Finset.union_comm,Nat.add_comm] at cost
    exact nonadj_oriented bd p4 pe qb qa cost (by omega) xb xa yb ya ne ncb nca ab
  exact nonadj_oriented bd p4 pe qa qb cost (by omega) xa xb ya yb ne nca ncb a

end Descent
