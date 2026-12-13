import TenList
/- Bit columns simultaneously certify many upper bounds on cover size. No minimality search is trusted.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

/-- Bit k is set just when more than t of the words contain bit k. -/
def exceed : Row → ℕ → ℕ
  | [],_ => 0
  | a::l,0 => a ||| exceed l 0
  | a::l,t+1 => (a &&& exceed l t) ||| exceed l (t+1)

theorem exceed_iff : (exceed w t).testBit k = true ↔ t < w.countP (·.testBit k) := by
  induction w generalizing t with
  | nil => simp [exceed]
  | cons x l ih =>
    cases t <;> cases h : x.testBit k <;>
      simp only [exceed,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
                 ih,h,List.countP_cons] <;> simp
    omega

def columns (w : Row) (n : ℕ) := (List.range n).map (entry w)
def hitCols (w e : Row) := exceed (e.map (entry w)) 0
def selected (w : Row) (n k : ℕ) := (List.range n).filter fun i => (entry w i).testBit k
def book (n t : ℕ) (G : Grid) (w : Row) :=
  exceed (columns w n) t == 0 && G.all (fun e =>
    let a := exceed (columns w n) 0
    (a &&& hitCols w e) == a)

theorem no_excess (test : exceed (columns w n) t = 0) (k : ℕ) :
    (selected w n k).length ≤ t := by
  have h : ¬ (exceed (columns w n) t).testBit k = true := by simp [test]
  rw [exceed_iff,not_lt,columns,List.countP_map,List.countP_eq_length_filter] at h
  exact h

theorem hitCols_iff : (hitCols w e).testBit k = true ↔ ∃ i ∈ e, (entry w i).testBit k := by
  induction e with
  | nil => simp [hitCols,exceed]
  | cons i e ih =>
    change (entry w i ||| hitCols w e).testBit k = true ↔ _
    rw [Nat.testBit_or]
    simp [ih]

theorem selected_iff : i ∈ selected w n k ↔ i < n ∧ (entry w i).testBit k := by
  simp [selected]

theorem book.cover (b : book n t G w) (c : Chart H G n f) (s : t ≤ tau H)
    (active : (exceed (columns w n) 0).testBit k) : IsTauSet H (put f (selected w n k)) := by
  obtain ⟨count,ok⟩ := (Bool.and_eq_true ..).mp b
  have cov : IsTransversal H (put f (selected w n k)) := by
    intro u hu
    rw [c.eq] at hu
    obtain ⟨e,he,rfl⟩ := build_mem.mp hu
    have h : exceed (columns w n) 0 &&& hitCols w e = exceed (columns w n) 0 :=
      beq_iff_eq.mp (List.all_eq_true.mp ok e he)
    have ht := congrArg (fun x : ℕ => x.testBit k) h
    simp only [Nat.testBit_and,active,Bool.true_and] at ht
    obtain ⟨i,hi,bit⟩ := hitCols_iff.mp ht
    exact ⟨f i,Finset.mem_inter.mpr ⟨put_mem.mpr ⟨i,hi,rfl⟩,
      put_mem.mpr ⟨i,selected_iff.mpr ⟨within c.small he hi,bit⟩,rfl⟩⟩⟩
  exact ⟨cov,le_antisymm ((put_size ..).trans ((no_excess (beq_iff_eq.mp count) k).trans s)) (tau_le_card cov)⟩

theorem book.from_hit (b : book n t G w) (c : Chart H G n f) (s : t ≤ tau H)
    (hi : i < n) (bit : (entry w i).testBit k) : IsTauSet H (put f (selected w n k)) :=
  book.cover b c s ((hitCols_iff (e:=List.range n) (w:=w)).mpr ⟨i,List.mem_range.mpr hi,bit⟩)

theorem selected_put (f : ℕ → ℝ) (hi : i < n) (bit : (entry w i).testBit k) :
    f i ∈ put f (selected w n k) := put_mem.mpr ⟨i,selected_iff.mpr ⟨hi,bit⟩,rfl⟩

#print axioms book.cover
end PA757.Review.Tables
