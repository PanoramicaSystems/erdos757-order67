import TableBlock
/- Pair compatibility, leaf corners and deletion checks.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

def CloseOK (H : sys) := ∀ x ∈ verts H, ∀ y ∈ verts H,
  deg H x ≤ 2 → deg H y ≤ 2 → Incomp H x y → Share H x y
def TenOK (H : sys) := ∀ x ∈ verts H, ∀ y ∈ verts H,
  Incomp H x y → deg H x = 1 ∨ deg H y = 1
def CornerOK (H : sys) := ∀ x y, Share H x y → deg H x = 1 → deg H y = 2 → J (del H {y}) ≤ 1

def goodPairs (n : ℕ) (G : Grid) (w : Row) (ten : Bool) :=
  (List.range n).all fun i => (List.range n).all fun j =>
    (entry w i &&& entry w j) != 0 ||
      ((!openPair G i j || decide (2 < occ G i) || decide (2 < occ G j)) &&
        (!ten || occ G i == 1 || occ G j == 1))

theorem goodPairs.sound {ten : Bool} (c : Chart H G n f) (m : G.length = H.card)
    (b : book n t G w) (s : t ≤ tau H) (h : goodPairs n G w ten) :
    CloseOK H ∧ (ten → TenOK H) := by
  have result : ∀ x ∈ verts H, ∀ y ∈ verts H, Incomp H x y →
      (deg H x ≤ 2 → deg H y ≤ 2 → Share H x y) ∧ (ten → deg H x = 1 ∨ deg H y = 1) := by
    intro x hx y hy bad
    obtain ⟨i,hi,rfl⟩ := c.point hx
    obtain ⟨j,hj,rfl⟩ := c.point hy
    have test := List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range.mpr hi))
      _ (List.mem_range.mpr hj)
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
      Bool.not_eq_true',decide_eq_true_eq] at test
    rcases test with bit|⟨p,q⟩
    · obtain ⟨k,hk⟩ := bit_nonempty bit
      rw [Nat.testBit_and] at hk
      obtain ⟨a,d⟩ := (Bool.and_eq_true ..).mp hk
      exact (bad _ (book.from_hit b c s hi a) ⟨selected_put _ hi a,selected_put _ hj d⟩).elim
    rw [c.degree m hi,c.degree m hj]
    refine ⟨fun _ _ => c.share (by rcases p with (q|q)|q; exact q; omega; omega),?_⟩
    intro yes
    simpa [yes] using q
  exact ⟨fun x hx y hy dx dy ip => (result x hx y hy ip).1 dx dy,
    fun h x hx y hy ip => (result x hx y hy ip).2 h⟩

abbrev Blocks := List (ℕ × Grid)
def cornerTest (n : ℕ) (G : Grid) (leaf : ℕ) (B : Blocks) :=
  (List.range n).all fun j => occ G j != 2 || openPair G leaf j ||
    match B[j]? with
    | some (i,W) => onlyAt n (omitLabel G j) i W
    | none => false

theorem cornerTest.sound {B : Blocks} (c : Chart H G n f) (m : G.length = H.card)
    (h : onlyAt n G i L) (v : cornerTest n G i B) : CornerOK H := by
  intro x y sh dx dy
  obtain ⟨rfl,hi⟩ := onlyAt.point (c.slice m) h (Eligible.leaf dx)
  obtain ⟨j,hj,rfl⟩ := c.point sh.symm.mem
  have res := List.all_eq_true.mp v _ (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true,bne_iff_ne,c.open_iff hi hj] at res
  rcases res with (bad|bad)|res
  · exact (bad ((c.degree m hj).symm.trans dy)).elim
  · exact (bad sh).elim
  split at res
  · exact onlyAt.bound (c.omit m hj) res
  contradiction

#print axioms goodPairs.sound
#print axioms cornerTest.sound
end PA757.Review.Tables
