import PushModel
/- Reusing the name of a removed vertex and recovering an ordered pair from a named triple.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}
variable {r' : Row} {log : Grid} {p : link} {marks : ℝ → ℕ}

theorem Chart.recycle (c : Chart K G n f) (l : G.length = K.card) (hi : i < n)
    (same : ∀ j < n, j ≠ i → g j = f j) :
    build g (omitLabel G i) = del K {f i} := by
  rw [(c.omit l hi).eq]
  ext a
  have agree {e : Row} (he : e ∈ omitLabel G i) : put g e = put f e := by
    obtain ⟨he,no⟩ := List.mem_filter.mp he
    apply congrArg List.toFinset
    apply List.map_congr_left
    intro j hj
    exact same _ (within c.small he hj) (fun eq => by subst j;simp [hj] at no)
  rw [build_mem,build_mem]
  constructor
  · rintro ⟨e,he,rfl⟩
    exact ⟨_,he,(agree he).symm⟩
  rintro ⟨e,he,rfl⟩
  exact ⟨_,he,agree he⟩

theorem Chart.row_named (c : Chart K G n f) (hx : ({x,y,f i}:link) ∈ K) (hi : i < n) :
    ∃ e ∈ twoAt G i, put f e = {x,y,f i} := by
  obtain ⟨e,he,h⟩ := build_mem.mp (c.eq ▸ hx : _ ∈ build f G)
  exact ⟨_,List.mem_filter.mpr ⟨he,List.contains_iff_mem.mpr
    ((c.mem hi he).mp (by rw [h];simp))⟩,h⟩

theorem Chart.ordered (c : Chart K G n f) (he : e ∈ twoAt G i) (eq : put f e = {x,y,f i})
    (a : InA K) : ∃ j k, (j,k) ∈ picks (e.erase i) ∧
      j < n ∧ k < n ∧ j ≠ i ∧ k ≠ i ∧ f j = x ∧ f k = y := by
  have he := (List.mem_filter.mp he).1
  obtain ⟨xy,xi,yi⟩ := triple_ne a.1 (eq ▸ c.edge he : ({x,y,f i}:link) ∈ K)
  obtain ⟨j,hj,ex⟩ := put_mem.mp (show x ∈ put f e by rw [eq];simp)
  obtain ⟨k,hk,ey⟩ := put_mem.mp (show y ∈ put f e by rw [eq];simp)
  have ji : j ≠ i := fun h => xi (by rw [← h,ex])
  have ki : k ≠ i := fun h => yi (by rw [← h,ey])
  have jk : j ≠ k := fun h => xy (by rw [← ex,← ey,h])
  exact ⟨j,k,mem_picks ((List.mem_erase_of_ne ji).mpr hj) ((List.mem_erase_of_ne ki).mpr hk) jk,
    within c.small he hj,within c.small he hk,ji,ki,ex,ey⟩

theorem Chart.named_change (c : Chart K G n f) (he : e ∈ twoAt G i) (eq : put f e = {x,y,f i})
    (a : InA K) (hi : i < n) (same : ∀ j < n, j ≠ i → g j = f j) :
    put g e = {g i,x,y} := by
  obtain ⟨j,k,_,hj,hk,ji,ki,ex,ey⟩ := c.ordered he eq a
  have he := (List.mem_filter.mp he).1
  have ee : ∀ l ∈ e, l = i ∨ l = j ∨ l = k := by
    intro l hl
    have h : f l ∈ put f e := put_mem.mpr ⟨_,hl,rfl⟩
    rw [eq,← ex,← ey] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    have lt := within c.small he hl
    exact h.elim (fun t => .inr (.inl (c.same lt hj t)))
      (fun t => t.elim (fun t => .inr (.inr (c.same lt hk t))) (fun t => .inl (c.same lt hi t)))
  ext p
  simp only [put_mem,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨l,hl,rfl⟩
    rcases ee _ hl with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl ((same _ hj ji).trans ex))
    exact .inr (.inr ((same _ hk ki).trans ey))
  rintro (rfl|rfl|rfl)
  · exact ⟨i,(c.mem hi he).mp (by rw [eq];simp),rfl⟩
  · exact ⟨j,(c.mem hj he).mp (by rw [eq,ex];simp),(same _ hj ji).trans ex⟩
  exact ⟨k,(c.mem hk he).mp (by rw [eq,ey];simp),(same _ hk ki).trans ey⟩

#print axioms Chart.named_change
end PA757.Review.Tables
