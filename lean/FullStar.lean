import Grid8
/- An unmet triple can be rejected by an explicit F7 after all three spokes are restored.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}
variable {r' : Row} {log : Grid} {p : link} {marks : ℝ → ℕ}

def spoked (n : ℕ) (G : Grid) (e r r' : Row) :=
  (n :: e) :: (n :: r) :: (n :: r') :: G

def fullTest (n : ℕ) (G : Grid) (w : Row) (log : Grid) (e r r' : Row) :=
  (mask e &&& mask r') != 0 || (mask r &&& mask r') != 0 ||
    (hitCols w e &&& hitCols w r &&& hitCols w r') != 0 ||
    log.any (fWitness (n+1) (spoked n G e r r'))

def screen (n : ℕ) (G : Grid) (w : Row) (log : Grid) (e r : Row) :=
  (mask e &&& mask r) != 0 || wide n G true w e r ||
    (requests G n true).all (fullTest n G w log e r)

def checked20 (G : Grid) (w : Row) (log : Grid) :=
  bounded 20 G && G.length == 15 && decide (20 ≤ w.length) && book 20 8 G w &&
    checkPairs (screen 20 G w log) (requests G 20 true)

theorem spoked_repr (c : Chart K G n f) (fresh : x ∉ verts K)
    (se : ∀ i ∈ e, i < n) (sr : ∀ i ∈ r, i < n) (sp : ∀ i ∈ r', i < n) :
    ∃ g : ℕ → ℝ, Set.InjOn g ↑(Finset.range (n+1)) ∧
      build g (spoked n G e r r') = insert (insert x (put f e))
        (insert (insert x (put f r)) (insert (insert x (put f r')) K)) := by
  let g := fun i => if i = n then x else f i
  have gn : g n = x := by simp [g]
  have agree : ∀ i < n, g i = f i := fun i hi => ite_eq_right hi.ne
  have each (v : Row) (sm : ∀ i ∈ v, i < n) : put g v = put f v :=
    congrArg List.toFinset (List.map_congr_left (fun i hi => agree i (sm i hi)))
  refine ⟨g,?_,?_⟩
  · intro i hi j hj eq
    have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|li
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lj
      · rfl
      rw [gn,agree _ lj] at eq
      exact (fresh (eq.symm ▸ c.vert lj)).elim
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lj
    · rw [gn,agree _ li] at eq
      exact (fresh (eq ▸ c.vert li)).elim
    rw [agree _ li,agree _ lj] at eq
    exact c.same li lj eq
  rw [spoked,build_cons,build_cons,build_cons,put_cons,put_cons,put_cons,gn,
    each _ se,each _ sr,each _ sp,build_congr c.small agree,← c.eq]

theorem fullTest.meet (c : Chart K G n f) (b : book n t G w) (s : t ≤ tau K)
    (se : ∀ i ∈ e, i < n) (sr : ∀ i ∈ r, i < n) (sp : ∀ i ∈ r', i < n)
    (de : Disjoint (put f e) (put f r')) (dr : Disjoint (put f r) (put f r'))
    (fresh : x ∉ verts K) (ok : InA H)
    (sub : K ⊆ H) (he : insert x (put f e) ∈ H) (hr : insert x (put f r) ∈ H)
    (hp : insert x (put f r') ∈ H) (test : fullTest n G w log e r r') :
    CanMeet K {put f e, put f r, put f r'} := by
  simp only [fullTest,Bool.or_eq_true,bne_iff_ne,List.any_eq_true] at test
  rcases test with ((a|a)|a)|⟨l,_,bad⟩
  · exact (Finset.not_disjoint_iff_nonempty_inter.mpr (bits_meet a) de).elim
  · exact (Finset.not_disjoint_iff_nonempty_inter.mpr (bits_meet a) dr).elim
  · obtain ⟨k,h⟩ := bit_nonempty a
    simp only [Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨⟨a₁,a₂⟩,a₃⟩ := h
    obtain ⟨i,hi,bit⟩ := hitCols_iff.mp a₁
    refine ⟨_,book.from_hit b c s (se i hi) bit,?_⟩
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact selected_hit _ se a₁
    · exact selected_hit _ sr a₂
    exact selected_hit _ sp a₃
  obtain ⟨g,inj,eq⟩ := spoked_repr c fresh se sr sp
  exfalso
  apply fWitness.deny bad inj
  rw [eq]
  exact (ok.mono (Finset.insert_subset he (Finset.insert_subset hr (Finset.insert_subset hp sub)))).2

#print axioms fullTest.meet
end PA757.Review.Tables
