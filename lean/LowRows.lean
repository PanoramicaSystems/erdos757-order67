import LowCases
/- The finite inputs at 10 and 22 and the numerical rows of Local §7.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem Prior.below (he : Prior M) (h : N ≤ M) : Prior N :=
  fun _ a c m => he _ a c (m.trans_le h)

def Focused (H : sys) :=
  Vector H 10 7 4 ∨ (Vector H 22 17 9 ∧ LowKind H ∧ Prior H.card)

/-- Precisely the local requirements at two orders. The finite checks
    in proof/Finite.md test all admitted inputs without a sparsity hypothesis. -/
structure LocalInput : Prop where
  leaves : ∀ H, Allowed H → CutFree H → Focused H →
    (∀ x, Eligible H x → deg H x = 1) ∧ UniqueLeaf H
  meet : ∀ H, Allowed H → CutFree H → Focused H →
    (∃ x, deg H x = 1) → ∀ D b, ¬ Trio H D b
  close : ∀ H, Allowed H → CutFree H → Focused H →
    ∀ x ∈ verts H, ∀ y ∈ verts H, deg H x ≤ 2 → deg H y ≤ 2 → Incomp H x y → Share H x y
  ten : ∀ H, Allowed H → CutFree H → Vector H 10 7 4 →
    ∀ x ∈ verts H, ∀ y ∈ verts H, Incomp H x y → deg H x = 1 ∨ deg H y = 1
  corner : ∀ H, Allowed H → CutFree H → Vector H 22 17 9 → Prior H.card →
    ∀ x y, Share H x y → deg H x = 1 → deg H y = 2 → J (del H {y}) ≤ 1

theorem LocalInput.atom (i : LocalInput) : TenLeaf :=
  fun H a c h => (i.leaves H a c (.inl h.1)).2

theorem LocalInput.cap (i : LocalInput) (a : Allowed H) (c : CutFree H)
    (v : Focused H) : J H ≤ 1 := by
  obtain ⟨l,u⟩ := i.leaves _ a c v
  by_cases ex : ∃ x, Eligible H x
  · obtain ⟨x,hx⟩ := ex
    exact (u.max (l x hx)).le
  push Not at ex
  exact (J_zero ex).le.trans (by decide)

theorem LocalInput.ten_is (i : LocalInput) (a : Allowed H) (c : CutFree H)
    (v : Vector H 10 7 4) (k : LowKind H) : Atom H := by
  refine ⟨v,?_⟩
  rcases k with h|⟨x,hx,y,hy,_,_,ip⟩
  · exact h
  exact (i.ten _ a c v _ hx _ hy ip).elim (fun dx => ⟨x,dx⟩) fun dy => ⟨y,dy⟩

def Row (H : sys) (n m t j : ℕ) := Vector H n m t ∧ J H ≤ j

def LowRow (H : sys) :=
  Row H 3 1 1 1 ∨ Row H 10 7 4 1 ∨ Row H 22 17 9 1 ∨ Row H 34 27 14 3 ∨
  Row H 38 32 16 4 ∨ Row H 46 37 19 5 ∨ Row H 50 42 21 6 ∨ Row H 58 47 24 7

def LowFive (H : sys) :=
  Row H 10 7 4 1 ∨ Row H 22 17 9 1 ∨ Row H 34 27 14 3 ∨ Row H 38 32 16 4 ∨ Row H 46 37 19 5

def LowThree (H : sys) := Row H 10 7 4 1 ∨ Row H 22 17 9 1 ∨ Row H 34 27 14 3

theorem Row.min {n m t j : ℕ} (h : Row H n m t j) :
    162*(n:ℤ) + 135*m - 657*t - 2*j + 90 ≤ val H := by
  rw [val_eq,h.1.verts,h.1.edges,h.1.cover]
  have := h.2
  omega

theorem LowRow.five (h : LowRow H) (v : val H ≤ 47) : LowFive H := by
  rcases h with h|h|h|h|h|h|h|h
  · have := h.min;omega
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))
  · have := h.min;omega
  · have := h.min;omega

theorem LowRow.three (h : LowRow H) (v : val H ≤ 43) : LowThree H := by
  rcases h.five (by omega) with h|h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · have := h.min;omega
  · have := h.min;omega

theorem LowRow.two (h : LowRow H) (v : val H ≤ 38) : Row H 10 7 4 1 ∨ Row H 22 17 9 1 := by
  rcases h.three (by omega) with h|h|h
  · exact .inl h
  · exact .inr h
  · have := h.min;omega

theorem LowRow.ten (h : LowRow H) (v : val H ≤ 33) : Row H 10 7 4 1 := by
  rcases h.two (by omega) with h|h
  · exact h
  have := h.min; omega

theorem LowRow.one (a : InA H) (one : H.card = 1) : LowRow H := by
  obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp one
  have h3 := a.1.card3 _ (Finset.mem_singleton_self e)
  have hl := value_single h3
  have ht := tau_singleton h3
  rw [val_eq,verts_singleton,h3,ht,one] at hl
  exact .inl ⟨⟨by rw [verts_singleton,h3],one,ht⟩,by omega⟩

theorem LowRow.at10 (i : LocalInput) (a : Allowed H) (c : CutFree H) (v : Vector H 10 7 4) :
    LowRow H := .inr (.inl ⟨v,i.cap a c (.inl v)⟩)

theorem LowRow.at22 (i : LocalInput) (a : Allowed H) (c : CutFree H) (k : LowKind H) (he : Prior H.card) (v : Vector H 22 17 9) :
    LowRow H := .inr (.inr (.inl ⟨v,i.cap a c (.inr ⟨v,k,he⟩)⟩))

theorem DoubleLeaf.impossible (h : DoubleLeaf K H) (i : LocalInput) (v : val K ≤ 52)
    (r : LowRow H) : False := by
  have := h.price
  obtain ⟨x,y,dx,dy,ne⟩ := h.two
  have hl := i.atom H h.a h.c ⟨(r.ten (by omega)).1,x,dx⟩
  exact ne (hl _ dy _ (Eligible.leaf dx))

#print axioms DoubleLeaf.impossible
end PA757.Review.Psi
