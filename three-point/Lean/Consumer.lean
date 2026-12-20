import LowSlack

open Liu757 OpenProblemsLab.HY
namespace Consumer

theorem two : ∀ E : Finset (Finset ℕ), ∀ V : Finset ℕ,
    InQ E → verts E ⊆ V →
    (∃ X Y : Finset ℕ, X ⊆ V ∧ Y ⊆ V ∧ X.Nonempty ∧ Y.Nonempty ∧
      Disjoint X Y ∧ (V \ (X ∪ Y)).card ≤ 2 ∧ ∀ e ∈ E, Disjoint e X ∨ Disjoint e Y) →
    9 * τ E + 3 ≤ 4 * V.card :=
  fun _ _ q v c => Descent.fixed_cut_bound q v c

theorem pair : ∀ E : Finset (Finset ℕ), ∀ x y : ℕ,
    InQ E → 3 * (verts E).card + E.card = 9 * τ E + 1 →
    x ∈ verts E → y ∈ verts E → x ≠ y → (∀ e ∈ E, x ∈ e → y ∉ e) →
    ∃ T : Finset ℕ, (IsTransversal E T ∧ T.card = τ E) ∧ x ∈ T ∧ y ∈ T :=
  fun _ _ _ q s hx hy ne nc => Descent.pair_e q s hx hy ne nc

theorem plus_four : ∀ A B : Finset (Finset ℕ), ∀ x y : ℕ,
    InQ (A ∪ B) → Disjoint A B → verts A ∩ verts B = {x,y} →
    x ≠ y → (∀ e ∈ A ∪ B, x ∈ e → y ∉ e) →
    9 * τ (A ∪ B) + 4 ≤ 4 * (verts (A ∪ B)).card := by
  intro A B x y q d eq ne nc
  have h := Descent.nonadjacent_split q d eq ne nc
  have xa : x ∈ verts A := (Finset.mem_inter.mp (eq.symm ▸
    (show x ∈ ({x,y} : Finset ℕ) by simp) : x ∈ verts A ∩ verts B)).1
  obtain ⟨e,he,_⟩ := mem_verts.mp xa
  have g := q.gap _ (Finset.Subset.refl _) ⟨e,Finset.mem_union_left _ he⟩
  omega

end Consumer

#print axioms Consumer.two
#print axioms Consumer.pair
#print axioms Consumer.plus_four
