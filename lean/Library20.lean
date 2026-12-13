import Screen20
/- Books for the 8, 10 and 17 point components. Only certified covers are used to discard candidates.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}
variable {r' : Row} {log : Grid} {p : link} {marks : ℝ → ℕ}

structure Mini where
  n : ℕ
  t : ℕ
  grid : Grid
  w : Row

def SmallBook (a : Mini) := bounded a.n a.grid && book a.n a.t a.grid a.w

structure Reading (A : sys) (a : Mini) (f : ℕ → ℝ) : Prop where
  c : Chart A a.grid a.n f
  m : a.grid.length = A.card
  b : book a.n a.t a.grid a.w
  t : a.t ≤ tau A

def Mini.low (a : Mini) (i : ℕ) := decide (occ a.grid i ≤ 2)
def Mini.poor (a : Mini) (i : ℕ) :=
  (List.range a.n).filter fun j => a.low j && (entry a.w i &&& entry a.w j) == 0
def Mini.hubs (a : Mini) :=
  (List.range a.n).filter fun i => a.low i && !(a.poor i).isEmpty

theorem book.off (b : book n t G w) (c : Chart H G n f) (s : t ≤ tau H)
    (hi : i < n) (hj : j < n) (bad : Incomp H (f i) (f j)) : entry w i &&& entry w j = 0 := by
  by_contra h
  obtain ⟨k,bit⟩ := bit_nonempty h
  rw [Nat.testBit_and] at bit
  obtain ⟨u,v⟩ := (Bool.and_eq_true ..).mp bit
  exact bad _ (book.from_hit b c s hi u) ⟨selected_put _ hi u,selected_put _ hj v⟩

namespace Reading
variable {a : Mini} (b : Reading A a f)
include b

theorem low {i} (hi : i < a.n) (d : deg A (f i) ≤ 2) : a.low i := by
  rw [b.c.degree b.m hi] at d
  exact decide_eq_true d

theorem poor {i} (hi : i < a.n) (hy : y ∈ verts A) (dy : deg A y ≤ 2)
    (bad : Incomp A (f i) y) : ∃ j ∈ a.poor i, j < a.n ∧ f j = y := by
  obtain ⟨j,hj,rfl⟩ := b.c.point hy
  exact ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,(Bool.and_eq_true ..).mpr
    ⟨b.low hj dy,beq_iff_eq.mpr (book.off b.b b.c b.t hi hj bad)⟩⟩,hj,rfl⟩

theorem hub (hx : x ∈ verts A) (dx : deg A x ≤ 2) (hy : y ∈ verts A) (dy : deg A y ≤ 2)
    (bad : Incomp A x y) : ∃ i ∈ a.hubs, i < a.n ∧ f i = x := by
  obtain ⟨i,hi,rfl⟩ := b.c.point hx
  obtain ⟨j,hj,_⟩ := b.poor hi hy dy bad
  refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,(Bool.and_eq_true ..).mpr
    ⟨b.low hi dx,?_⟩⟩,hi,rfl⟩
  cases eq : a.poor i with
  | nil => simp [eq] at hj
  | cons => rfl

end Reading

def six17 := [cell17_0,cell17_1,cell17_2,cell17_3,cell17_4,cell17_5]

theorem Seventeen.listed (s : Seventeen K) : Shown six17 K := by
  have hc : certify 17 13 7 six17 plainList plainTests := by decide +kernel
  have v := s.v
  exact certify.sound ⟨s.a.inA,s.c,v.verts.ge,v.edges.symm,v.cover.ge,by rw [v.edges];decide⟩
    hc (plain_charts (rooted17 s.a s.c v))

theorem serve17 (s : Seventeen K) : P32 K := by
  obtain ⟨G,hg,mo⟩ := Seventeen.listed s
  have sub : G ∈ cell17_Rows := by
    simp only [six17,List.mem_cons,List.not_mem_nil,or_false] at hg
    simp only [cell17_Rows,List.mem_cons,List.not_mem_nil,or_false]
    tauto
  exact (cell17_done sub K s.v mo).p32 (by decide)

#print axioms serve17
end PA757.Review.Tables
