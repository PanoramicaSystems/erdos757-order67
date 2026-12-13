import LowMoves
/- The low table, without any inductive assumptions on the current edge count.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem Prior.table (he : Prior M) (i : LocalInput) (a : Allowed H) (c : CutFree H)
    (m : H.card ≤ M) (v : val H ≤ 52) (k : LowKind H) : LowRow H := by
  suffices enough : ∀ j, ∀ K : sys, K.card = j → Allowed K → CutFree K →
      K.card ≤ M → val K ≤ 52 → LowKind K → LowRow K from enough _ H rfl a c m v k
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro K eq a c m v k
    rcases he.low_cases i.atom a c m v k with one|vec|⟨A,B,h⟩|⟨L,h⟩|⟨F,h⟩|⟨T,h⟩
    · exact LowRow.one a.inA one
    · exact LowRow.at10 i a c vec
    · have := h.price
      have := h.va
      have := h.vb
      have := h.nm
      exact h.close i a c k (he.below m) v
        (ih A.card (by omega) _ rfl h.a h.ca (by omega) (by omega) (.inr h.ya))
        (ih B.card (by omega) _ rfl h.b h.cb (by omega) (by omega) (.inr h.yb))
    · have := h.small
      have := h.price
      obtain ⟨x,y,dx,-⟩ := h.two
      exact (h.impossible i v
        (ih L.card (by omega) _ rfl h.a h.c (by omega) (by omega) (.inl ⟨x,dx⟩))).elim
    · apply h.close i v
      intro C hc
      have := h.size
      have := Finset.card_le_card (isClosedIn_of_mem_comps hc).1
      have p := (deduct_other h.pay hc).trans h.price
      rw [h.three] at p
      exact ih C.card (by omega) _ rfl (h.a.component hc) (h.c _ hc)
        (by omega) (by omega) (.inr (h.bad _ hc))
    have := h.size
    have := h.price
    exact h.close i (he.below (by omega)) v (ih T.card (by omega) _ rfl h.a h.c (by omega) (by omega) (.inl h.leaf))

def Lshape (H : sys) (a q : ℤ) :=
  ((verts H).card : ℤ) = 12*a - 2 + 4*q ∧ (H.card : ℤ) = 10*a - 3 + 5*q ∧
    (tau H : ℤ) = 5*a - 1 + 2*q

theorem LowRow.param (r : LowRow H) (notone : H.card ≠ 1) :
    ∃ a q : ℤ, 1 ≤ a ∧ 0 ≤ q ∧ Lshape H a q := by
  rcases r with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
  · exact (notone h.edges).elim
  · exact ⟨1,0,by unfold Lshape;rw [h.verts,h.edges,h.cover];decide⟩
  · exact ⟨2,0,by unfold Lshape;rw [h.verts,h.edges,h.cover];decide⟩
  · exact ⟨3,0,by unfold Lshape;rw [h.verts,h.edges,h.cover];decide⟩
  · exact ⟨3,1,by unfold Lshape;rw [h.verts,h.edges,h.cover];decide⟩
  · exact ⟨4,0,by unfold Lshape;rw [h.verts,h.edges,h.cover];decide⟩
  · exact ⟨4,1,by unfold Lshape;rw [h.verts,h.edges,h.cover];decide⟩
  exact ⟨5,0,by unfold Lshape;rw [h.verts,h.edges,h.cover];decide⟩

theorem LowRow.orders (r : LowRow H) : Num.lowOrder (verts H).card ∧
    ((verts H).card = 22 → Vector H 22 17 9) := by
  unfold Num.lowOrder
  rcases r with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;>
    have := h.verts <;> constructor <;> first | omega | exact fun _ => h

theorem Prior.low_leaf (he : Prior M) (i : LocalInput) (a : Allowed H) (c : CutFree H)
    (m : H.card ≤ M) : Num.leafBound (verts H).card H.card (tau H) (leaves H).card := by
  intro z pos
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (leaves H).card by omega)
  have dx := (Finset.mem_filter.mp hx).2
  have := (Eligible.leaf dx).one
  have v := val_z H
  have h := he.table i a c m (by omega) (.inl ⟨x,dx⟩)
  refine ⟨h.orders.1,?_⟩
  intro eq
  have u := (i.leaves _ a c (.inr ⟨h.orders.2 (by omega),.inl ⟨x,dx⟩,he.below m⟩)).2
  suffices (leaves H).card ≤ 1 by omega
  apply Finset.card_le_one.mpr
  intro p hp q hq
  exact u q (Finset.mem_filter.mp hq).2 p (Eligible.leaf (Finset.mem_filter.mp hp).2)

#print axioms Prior.table
#print axioms Prior.low_leaf
end PA757.Review.Psi
