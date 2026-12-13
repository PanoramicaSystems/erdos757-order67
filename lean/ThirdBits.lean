import TablePairs
/- Parallel test for possible third points, conditional on serving two demands.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

def flags (p : ℕ → Bool) : Row → ℕ
  | [] => 0
  | x::xs => (p x).toNat ||| (flags p xs <<< 1)

theorem flags_bit {p : ℕ → Bool} (h : i < w.length) :
    (flags p w).testBit i = p (entry w i) := by
  induction w generalizing i with
  | nil => simp at h
  | cons a w ih =>
    rw [flags,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_bool_toNat]
    cases i with
    | zero => simp [entry]
    | succ i =>
      have sm : i < w.length := by simpa using h
      simp [ih sm,entry]

def candidatesAt (w : Row) (z : ℕ) := flags (fun a => (a &&& z) != 0) w

theorem third_bit {z : ℕ} (h : i < w.length) :
    (candidatesAt w z).testBit i = true ↔ (entry w i &&& z) ≠ 0 := by
  rw [candidatesAt,flags_bit h,bne_iff_ne]

def allButOne (n u : ℕ) :=
  u == (2^n-1) || (List.range n).any fun i => (u ||| 2^i) == (2^n-1)

theorem allButOne.hit {u : ℕ} (h : allButOne n u) (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    u.testBit i ∨ u.testBit j := by
  rcases (Bool.or_eq_true ..).mp h with eq|some
  · left
    rw [beq_iff_eq.mp eq,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hi
  obtain ⟨l,_,eq⟩ := List.any_eq_true.mp some
  have h1 := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp eq)
  have h2 := congrArg (fun u : ℕ => u.testBit j) (beq_iff_eq.mp eq)
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi,decide_eq_true hj,Bool.or_eq_true,decide_eq_true_eq] at h1 h2
  grind only

def panel (G : Grid) (low : Bool) (i : ℕ) := !low || decide (occ G i ≤ 2)

def avoid (n : ℕ) (G : Grid) (low : Bool) := mask ((List.range n).filter fun i => !(panel G low i))

def wide (n : ℕ) (G : Grid) (low : Bool) (w e r : Row) :=
  allButOne n (mask e ||| mask r ||| avoid n G low |||
    candidatesAt w (hitCols w e &&& hitCols w r))

theorem wide_claim {low : Bool} (_hi : i < n) (wi : i < w.length)
    (sel : panel G low i) (ie : i ∉ e) (ir : i ∉ r)
    (test : (mask e ||| mask r ||| avoid n G low |||
      candidatesAt w (hitCols w e &&& hitCols w r)).testBit i) :
    ∃ k, (entry w i).testBit k ∧ (hitCols w e).testBit k ∧ (hitCols w r).testBit k := by
  simp only [Nat.testBit_or,Bool.or_eq_true,avoid,mask_bit,third_bit wi,List.mem_filter] at test
  obtain ⟨k,hk⟩ := bit_nonempty (test.resolve_left
    (by simp [ie,ir,sel]))
  exact ⟨k,by simpa only [Nat.testBit_and,Bool.and_eq_true] using hk⟩

theorem selected_hit (f : ℕ → ℝ) (sm : ∀ i ∈ e, i < n) (bit : (hitCols w e).testBit k) :
    (put f e ∩ put f (selected w n k)).Nonempty := by
  obtain ⟨i,hi,h⟩ := hitCols_iff.mp bit
  exact ⟨f i,Finset.mem_inter.mpr ⟨put_mem.mpr ⟨i,hi,rfl⟩,selected_put f (sm _ hi) h⟩⟩

theorem wide.serve {low : Bool} (c : Chart H G n f) (b : book n t G w) (s : t ≤ tau H)
    (len : n ≤ w.length) (test : wide n G low w e r)
    (se : ∀ i ∈ e, i < n) (sr : ∀ i ∈ r, i < n)
    (hi : i < n) (hj : j < n) (ne : i ≠ j) (pi : panel G low i) (pj : panel G low j)
    (ie : i ∉ e) (ir : i ∉ r) (je : j ∉ e) (jr : j ∉ r) :
    CanMeet H {put f e,put f r,{f i,f j}} := by
  have one := allButOne.hit test hi hj ne
  have goal : ∃ k, ((entry w i).testBit k ∨ (entry w j).testBit k) ∧
      (hitCols w e).testBit k ∧ (hitCols w r).testBit k := by
    rcases one with h|h
    · obtain ⟨k,u,v⟩ := wide_claim hi (hi.trans_le len) pi ie ir h
      exact ⟨k,.inl u,v⟩
    obtain ⟨k,u,v⟩ := wide_claim hj (hj.trans_le len) pj je jr h
    exact ⟨k,.inr u,v⟩
  obtain ⟨k,h,he,hr⟩ := goal
  refine ⟨put f (selected w n k),?_,?_⟩
  · exact show IsTauSet H (put f (selected w n k)) from h.elim
      (book.from_hit b c s hi) (book.from_hit b c s hj)
  intro u hu
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact selected_hit _ se he
  · exact selected_hit _ sr hr
  rcases h with a|a
  · exact ⟨f i,Finset.mem_inter.mpr ⟨by simp,selected_put f hi a⟩⟩
  exact ⟨f j,Finset.mem_inter.mpr ⟨by simp,selected_put f hj a⟩⟩

#print axioms wide.serve
end PA757.Review.Tables
