import TableSlice
/- Witnesses ruling out eligible selections in a chart or its restriction.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

def crosses (n : ℕ) (G : Grid) (i a b z : ℕ) :=
  decide (a < n) && decide (b < n) && decide (z < n) &&
  i != a && i != b && i != z &&
  !openPair G i a && !openPair G i b && !openPair G a z && !openPair G b z &&
  G.all (fun e => !(e.contains i && e.contains a && e.contains b))

theorem crosses.deny {a b z : ℕ} (c : Slice H G n f) (hi : i < n)
    (h : crosses n G i a b z) (el : Eligible H (f i)) : False := by
  simp only [crosses,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hz⟩,ia⟩,ib⟩,iz⟩,sa⟩,sb⟩,az⟩,bz⟩,abs⟩ := h
  obtain ⟨e,he,ie,ae⟩ := c.share sa
  obtain ⟨r,hr,ir,br⟩ := c.share sb
  have ne : e ≠ r := by
    rintro rfl
    rw [c.eq] at he
    obtain ⟨l,hl,rfl⟩ := build_mem.mp he
    have := List.all_eq_true.mp abs l hl
    simp [(c.mem hi hl).mp ie,(c.mem ha hl).mp ae,(c.mem hb hl).mp br] at this
  have eq := el.opp e he r hr ne ie ir (f a) ae (fun e => ia (c.same hi ha e.symm))
    (f b) br (fun e => ib (c.same hi hb e.symm)) _ (c.share az) (c.share bz)
  exact iz (c.same hi hz eq.symm)

def rejected (n : ℕ) (G : Grid) (i : ℕ) (w : Row) :=
  occ G i == 0 || decide (2 < occ G i) || crosses n G i (entry w 0) (entry w 1) (entry w 2)

def onlyAt (n : ℕ) (G : Grid) (j : ℕ) (W : Grid) :=
  (List.range n).all fun i => i == j || rejected n G i (W[i]?.getD [])

theorem onlyAt.point (c : Slice H G n f) (h : onlyAt n G j L) (el : Eligible H x) :
    x = f j ∧ j < n := by
  obtain ⟨i,hi,rfl⟩ := c.point el.mem
  have test := List.all_eq_true.mp h _ (List.mem_range.mpr hi)
  simp only [rejected,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at test
  rcases test with e|(z|d)|b
  · exact e ▸ ⟨rfl,hi⟩
  · have := c.degree hi
    have := one_le_deg el.mem
    omega
  · have := c.degree hi
    have := el.low
    omega
  exact (crosses.deny c hi b el).elim

theorem onlyAt.bound (c : Slice H G n f) (h : onlyAt n G j L) : J H ≤ 1 := by
  obtain ⟨X,p,e⟩ := best H
  rw [← e]
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact (onlyAt.point c h (p.yes _ hx)).1.trans (onlyAt.point c h (p.yes _ hy)).1.symm

def leafCert (n : ℕ) (G : Grid) (j : ℕ) (W : Grid) :=
  onlyAt n G j W && (decide (n ≤ j) || occ G j == 1)

def LeavesOK (H : sys) := (∀ x, Eligible H x → deg H x = 1) ∧ UniqueLeaf H

theorem leafCert.sound (c : Slice H G n f) (h : leafCert n G j L) : LeavesOK H := by
  obtain ⟨h,v⟩ := (Bool.and_eq_true ..).mp h
  constructor
  · intro x el
    obtain ⟨rfl,lo⟩ := onlyAt.point c h el
    rw [c.degree lo]
    simp [Nat.not_le.mpr lo] at v
    exact v
  intro x dx y hy
  exact (onlyAt.point c h hy).1.trans (onlyAt.point c h (Eligible.leaf dx)).1.symm

#print axioms leafCert.sound
end PA757.Review.Tables
