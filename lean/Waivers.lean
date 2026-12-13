import ThirdBits
/- Exceptions to the three-pair test require actual forbidden configurations after adding a centre.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

variable {log : Grid}

def waived (n : ℕ) (G log : Grid) (e r : Row) := log.any fun l =>
  let H := (n :: e) :: (n :: r) :: G
  let p := l.drop 2
  entry l 0 == mask e && entry l 1 == mask r &&
    (fWitness (n+1) H p || qWitness (n+1) H p)

def LegalTwo (H : sys) (log : Grid) (u v : link) :=
  log = [] ∨ ∃ x, x ∉ verts H ∧ Admissible (insert (insert x u) (insert (insert x v) H))

theorem LegalTwo.swap (h : LegalTwo H log u v) : LegalTwo H log v u := by
  rcases h with h|⟨x,hx,a⟩
  · exact .inl h
  exact .inr ⟨x,hx,by rw [Finset.insert_comm];exact a⟩

theorem waived.deny (c : Chart H G n f) (w : waived n G log e r)
    (allowed : LegalTwo H log (put f e) (put f r))
    (se : ∀ i ∈ e, i < n) (sr : ∀ i ∈ r, i < n) : False := by
  obtain ⟨l,hl,b⟩ := List.any_eq_true.mp w
  rcases allowed with rfl|⟨x,hx,legal⟩
  · simp at hl
  let g := fun i => if i = n then x else f i
  have gn : g n = x := by simp [g]
  have agree : ∀ i < n, g i = f i := fun i hi => ite_eq_right hi.ne
  have inj : Set.InjOn g ↑(Finset.range (n+1)) := by
    intro i hi j hj eq
    have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|li
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lj
      · rfl
      rw [gn,agree _ lj] at eq
      exact (hx (eq.symm ▸ c.vert lj)).elim
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lj
    · rw [gn,agree _ li] at eq
      exact (hx (eq ▸ c.vert li)).elim
    rw [agree _ li,agree _ lj] at eq
    exact c.same li lj eq
  have each (v : Row) (sm : ∀ i ∈ v, i < n) : put g v = put f v :=
    congrArg List.toFinset (List.map_congr_left (fun i hi => agree i (sm i hi)))
  let L := (n :: e) :: (n :: r) :: G
  have ad : Admissible (build g L) := by
    unfold L
    rw [build_cons,build_cons,put_cons,put_cons,gn,each _ se,each _ sr,
      build_congr c.small agree,← c.eq]
    exact legal
  rcases (Bool.or_eq_true ..).mp ((Bool.and_eq_true ..).mp b).2 with ff | qq
  · exact fWitness.deny ff inj ad.ha.2
  exact qWitness.deny qq inj ad.hq

def testTwo (n : ℕ) (G : Grid) (low : Bool) (w : Row) (log : Grid) (e r : Row) :=
  (mask e &&& mask r) != 0 || wide n G low w e r || waived n G log e r

def checkPairs (p : Row → Row → Bool) : Grid → Bool
  | [] => true
  | e :: G => G.all (p e) && checkPairs p G

theorem checkPairs.order {p : Row → Row → Bool} (h : checkPairs p G) (he : e ∈ G) (hr : r ∈ G)
    (ne : e ≠ r) : p e r ∨ p r e := by
  induction G with
  | nil => simp at he
  | cons x G ih =>
    obtain ⟨q,b⟩ := (Bool.and_eq_true ..).mp h
    rcases List.mem_cons.mp he with rfl|he'
    · exact .inl (List.all_eq_true.mp q _ ((List.mem_cons.mp hr).resolve_left ne.symm))
    rcases List.mem_cons.mp hr with rfl|hr'
    · exact .inr (List.all_eq_true.mp q _ he')
    exact ih b he' hr'

def requests (G : Grid) (n : ℕ) (low : Bool) :=
  (candidates n G).filter fun e => e.all (panel G low)

def reviewed (n : ℕ) (G : Grid) (low : Bool) (w : Row) (log : Grid) :=
  checkPairs (testTwo n G low w log) (requests G n low)

#print axioms waived.deny
end PA757.Review.Tables
