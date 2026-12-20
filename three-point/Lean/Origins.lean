import Window

/-!
# From six leaves to the starting condition

The three pairs receive fresh tips x,y,z. The two old neighbours of x
in its new triple are leaves in R, and their remaining neighbours have
degree two in R. These are the only old degree data needed by `Start`.
-/

namespace Descent

open Liu757 OpenProblemsLab.HY

/-- The three arm edges before attaching the four-edge pencil. -/
def arms (R : Fam) (x y z u v a b c d : ℕ) : Fam :=
  insert {x,u,v} (insert {y,a,b} (insert {z,c,d} R))

variable {R : Fam} {x y z u v a b c d : ℕ}

private lemma arm_support (hu : u ∈ verts R) (hv : v ∈ verts R) (x : ℕ) :
    verts (insert {x,u,v} R) = insert x (verts R) := by
  ext i
  rw [Finset.mem_insert]
  constructor
  · intro hi
    obtain ⟨e,he,hie⟩ := mem_verts.mp hi
    rcases Finset.mem_insert.mp he with rfl|he
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hie
      rcases hie with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr hu
      · exact Or.inr hv
    · exact Or.inr (subset_verts he hie)
  · rintro (rfl|hi)
    · exact mem_verts.mpr ⟨_,Finset.mem_insert_self ..,Finset.mem_insert_self ..⟩
    · exact verts_mono (Finset.subset_insert ..) hi

private lemma old_support
    (leaves : ∀ i ∈ ({u,v,a,b,c,d} : Pts), deg R i = 1) :
    ({u,v,a,b,c,d} : Pts) ⊆ verts R := by
  intro i hi
  have h : 0 < deg R i := by rw [leaves i hi]; decide
  obtain ⟨e,he⟩ := Finset.card_pos.mp h
  exact mem_verts.mpr ⟨e,Finset.mem_filter.mp he⟩

/-- All six old leaves belong to the old support, so only the tips are added. -/
theorem arms_verts
    (leaves : ∀ i ∈ ({u,v,a,b,c,d} : Pts), deg R i = 1) :
    verts (arms R x y z u v a b c d) = insert x (insert y (insert z (verts R))) := by
  have h := old_support leaves
  have h1 := h.trans (Finset.subset_insert ({z,c,d} : Pts) R |> verts_mono)
  have h2 := h1.trans (Finset.subset_insert ({y,a,b} : Pts) _ |> verts_mono)
  unfold arms
  rw [arm_support (h2 (show u ∈ _ by simp)) (h2 (show v ∈ _ by simp)),
      arm_support (h1 (show a ∈ _ by simp)) (h1 (show b ∈ _ by simp)),
      arm_support (h (show c ∈ _ by simp)) (h (show d ∈ _ by simp))]

private lemma arm_degree {e : Pts} (he : e ∉ R) (i : ℕ) :
    deg (insert e R) i = deg R i + if i ∈ e then 1 else 0 := by
  unfold deg
  rw [Finset.filter_insert]
  by_cases hi : i ∈ e
  · have hf : e ∉ R.filter (i ∈ ·) := fun h => he (Finset.mem_filter.mp h).1
    rw [ite_eq_left hi, ite_eq_left hi, Finset.card_insert_of_notMem hf]
  · rw [ite_eq_right hi, ite_eq_right hi, Nat.add_zero]

/-- The gap and the first two layers of degree information in the report
supply exactly `Start` at the tip x. No assumptions on common neighbours or
on the degrees beyond these layers are used. -/
theorem arms_start (gap : (verts R).card = R.card + 2)
    (leaves : ∀ i ∈ ({u,v,a,b,c,d} : Pts), deg R i = 1)
    (old : [u,v,a,b,c,d].Nodup) (tips : [x,y,z].Nodup)
    (fresh : Disjoint {x,y,z} (verts R))
    (nbrs : ∀ i ∈ ({u,v} : Pts), ∀ e ∈ R, i ∈ e → ∀ j ∈ e, j ≠ i → deg R j = 2) :
    Start (arms R x y z u v a b c d) x {y,z} := by
  have ho := old_support leaves
  have hzero (i : ℕ) (hi : i ∈ ({x,y,z} : Pts)) : deg R i = 0 := by
    have hn := Finset.disjoint_left.mp fresh hi
    unfold deg
    rw [Finset.filter_eq_empty_iff.mpr (fun _ he hm => hn (subset_verts he hm)),Finset.card_empty]
  have sep : Disjoint ({x,y,z} : Pts) ({u,v,a,b,c,d} : Pts) := fresh.mono_right ho
  have hx : x ∉ verts R := Finset.disjoint_left.mp fresh (by simp)
  have hy : y ∉ verts R := Finset.disjoint_left.mp fresh (by simp)
  have hz : z ∉ verts R := Finset.disjoint_left.mp fresh (by simp)
  simp [List.nodup_cons] at old tips
  simp at sep
  have hz' : ({z,c,d} : Pts) ∉ R := fun he => hz (subset_verts he (by simp))
  have hy' : ({y,a,b} : Pts) ∉ insert {z,c,d} R := by
    intro h
    have hmem := subset_verts h (show y ∈ ({y,a,b} : Pts) by simp)
    rw [arm_support (ho (show c ∈ _ by simp)) (ho (show d ∈ _ by simp))] at hmem
    simp [tips,hy] at hmem
  have hx' : ({x,u,v} : Pts) ∉ insert {y,a,b} (insert {z,c,d} R) := by
    intro h
    have hmem := subset_verts h (show x ∈ ({x,u,v} : Pts) by simp)
    have h1 := ho.trans (Finset.subset_insert ({z,c,d} : Pts) R |> verts_mono)
    rw [arm_support (h1 (show a ∈ _ by simp)) (h1 (show b ∈ _ by simp)),
        arm_support (ho (show c ∈ _ by simp)) (ho (show d ∈ _ by simp))] at hmem
    simp [tips,hx] at hmem
  have hd (i : ℕ) : deg (arms R x y z u v a b c d) i = deg R i +
      (if i ∈ ({z,c,d} : Pts) then 1 else 0) +
      (if i ∈ ({y,a,b} : Pts) then 1 else 0) +
      (if i ∈ ({x,u,v} : Pts) then 1 else 0) := by
    unfold arms
    rw [arm_degree hx',arm_degree hy',arm_degree hz']
  refine ⟨?_,?_,?_⟩
  · rw [arms_verts leaves, Finset.card_insert_of_notMem (by simp [tips,hx]),
      Finset.card_insert_of_notMem (by simp [tips,hy]),Finset.card_insert_of_notMem hz]
    unfold arms
    rw [Finset.card_insert_of_notMem hx',Finset.card_insert_of_notMem hy',
      Finset.card_insert_of_notMem hz']
    omega
  · intro i hi
    rw [hd,hzero i hi]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
    grind
  intro e he hxe i hie hix
  have heq : e = {x,u,v} := by
    rcases Finset.mem_insert.mp he with h|h
    · exact h
    rcases Finset.mem_insert.mp h with rfl|h
    · simp at hxe; grind
    rcases Finset.mem_insert.mp h with rfl|h
    · simp at hxe; grind
    exact (hx (subset_verts h hxe)).elim
  subst e
  have hi : i ∈ ({u,v} : Pts) := (Finset.mem_insert.mp hie).resolve_left hix
  constructor
  · rw [hd,leaves i (by simp at hi ⊢; grind)]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
    grind
  intro f hf hif hne j hjf hji
  have hR : f ∈ R := by
    have h := (Finset.mem_insert.mp hf).resolve_left hne
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases Finset.mem_insert.mp h with rfl|h
    · simp at hif; grind
    rcases Finset.mem_insert.mp h with rfl|h
    · simp at hif; grind
    exact h
  have hj : deg R j = 2 := nbrs i hi f hR hif j hjf hji
  have hjo : j ∉ ({u,v,a,b,c,d} : Pts) := fun hm => by rw [leaves j hm] at hj; contradiction
  have hjt : j ∉ ({x,y,z} : Pts) :=
    Finset.disjoint_left.mp fresh.symm (subset_verts hR hjf)
  rw [hd,hj]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hjt hjo ⊢
  grind

end Descent
