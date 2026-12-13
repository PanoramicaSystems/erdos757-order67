import LowRows
/- Closing the binary, unary and ternary rows by integer arithmetic.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

namespace Binary
variable (h : Binary K A B)
include h

theorem flip : Binary K B A := ⟨h.b,h.a,h.cb,h.ca,h.yb,h.ya,h.vb,h.va,
  by rw [add_comm]; exact h.price,by rw [add_comm (verts B).card]; exact h.nv,
  by rw [add_comm B.card]; exact h.nm,by rw [add_comm (tau B)]; exact h.nt,
  by rw [add_comm (J B)]; exact h.nj⟩

theorem first (i : LocalInput) (a : Allowed K) (c : CutFree K) (k : LowKind K)
    (he : Prior K.card) (r : Row A 10 7 4 1)
    (s : LowFive B) : LowRow K := by
  obtain ⟨⟨na,ma,ta⟩,ja⟩ := r
  have := h.nv
  have := h.nm
  have := h.nt
  have := h.nj
  rcases s with ⟨⟨n,m,t⟩,j⟩|⟨⟨n,m,t⟩,j⟩|⟨⟨n,m,t⟩,j⟩|⟨⟨n,m,t⟩,j⟩|⟨⟨n,m,t⟩,j⟩
  · exact LowRow.at22 i a c k he ⟨by omega,by omega,by omega⟩
  · exact .inr (.inr (.inr (.inl ⟨⟨by omega,by omega,by omega⟩,by omega⟩)))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨⟨by omega,by omega,by omega⟩,by omega⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟨by omega,by omega,by omega⟩,by omega⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨⟨by omega,by omega,by omega⟩,by omega⟩))))))

theorem close (i : LocalInput) (a : Allowed K) (c : CutFree K) (k : LowKind K)
    (he : Prior K.card) (v : val K ≤ 52)
    (r : LowRow A) (s : LowRow B) : LowRow K := by
  have := h.va
  have := h.vb
  have := h.price
  by_cases h1 : val A ≤ 33
  · exact h.first i a c k he (r.ten h1) (s.five (by omega))
  by_cases h2 : val B ≤ 33
  · exact h.flip.first i a c k he (s.ten h2) (r.five (by omega))
  rcases r.two (by omega) with rr|⟨⟨na,ma,ta⟩,ja⟩
  · exact h.first i a c k he rr (s.five (by omega))
  rcases s.two (by omega) with ss|⟨⟨nb,mb,tb⟩,jb⟩
  · exact h.flip.first i a c k he ss (r.five (by omega))
  have := h.nv
  have := h.nm
  have := h.nt
  have := h.nj
  exact .inr (.inr (.inr (.inr (.inr (.inl ⟨⟨by omega,by omega,by omega⟩,by omega⟩)))))
end Binary

theorem Unary.close (h : Unary K T) (i : LocalInput) (he : Prior T.card)
    (v : val K ≤ 52) (r : LowRow T) :
    LowRow K := by
  obtain ⟨D,b,u⟩ := h.fail
  have bad := fun vv => i.meet T h.a h.c vv h.leaf D b u
  have := h.price
  have := h.size
  have := h.drop
  have := h.gone
  have := h.loss
  rcases r.five (by omega) with q|q|⟨⟨n,m,t⟩,j⟩|q|⟨⟨n,m,t⟩,j⟩
  · exact (bad (.inl q.1)).elim
  · exact (bad (.inr ⟨q.1,.inl h.leaf,he⟩)).elim
  · exact .inr (.inr (.inr (.inr (.inl ⟨⟨by omega,by omega,by omega⟩,by omega⟩))))
  · have := q.min;omega
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟨by omega,by omega,by omega⟩,by omega⟩))))))

theorem LowThree.bounds (h : LowThree H) :
    ((verts H).card = 10 ∧ H.card = 7 ∧ tau H = 4 ∧ J H ≤ 1 ∧ 25 ≤ val H) ∨
    ((verts H).card = 22 ∧ H.card = 17 ∧ tau H = 9 ∧ J H ≤ 1 ∧ 34 ≤ val H) ∨
    ((verts H).card = 34 ∧ H.card = 27 ∧ tau H = 14 ∧ J H ≤ 3 ∧ 39 ≤ val H) := by
  rcases h with h|h|h
  · exact .inl ⟨h.1.verts,h.1.edges,h.1.cover,h.2,by have := h.min;omega⟩
  · exact .inr (.inl ⟨h.1.verts,h.1.edges,h.1.cover,h.2,by have := h.min;omega⟩)
  exact .inr (.inr ⟨h.1.verts,h.1.edges,h.1.cover,h.2,by have := h.min;omega⟩)

theorem Ternary.parameters (h : Ternary K F) (v : val K ≤ 52)
    (rows : ∀ C ∈ comps F, LowRow C) (hc : C ∈ comps F) :
    ∃ r : ℕ, 1 ≤ r ∧ (verts C).card + 2 = 12*r ∧ C.card + 3 = 10*r ∧
      tau C + 1 = 5*r ∧ J C ≤ r ∧ 18 + 7*(r:ℤ) ≤ val C := by
  have p := (deduct_other h.pay hc).trans h.price
  rw [h.three] at p
  rcases ((rows C hc).three (by omega)).bounds with r|r|r
  · exact ⟨1,by omega⟩
  · exact ⟨2,by omega⟩
  exact ⟨3,by omega⟩

theorem Ternary.close (h : Ternary K F) (i : LocalInput) (v : val K ≤ 52)
    (rows : ∀ C ∈ comps F, LowRow C) : LowRow K := by
  obtain ⟨A,B,C,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp h.three
  have ha : A ∈ comps F := by rw [eq];simp
  have hb : B ∈ comps F := by rw [eq];simp
  have hc : C ∈ comps F := by rw [eq];simp
  have hn : A ∉ ({B,C}:Finset sys) := by simp [ab,ac]
  obtain ⟨r1,h1⟩ := h.parameters v rows ha
  obtain ⟨r2,h2⟩ := h.parameters v rows hb
  obtain ⟨r3,h3⟩ := h.parameters v rows hc
  have pn := sum_card_verts_comps h.a.inA.edges_nonempty
  have pm := sum_card_comps h.a.inA.edges_nonempty
  have pt := tau_eq_sum_comps h.a.inA.edges_nonempty
  have pj := h.loss
  have pv := h.price
  rw [eq,Finset.sum_insert hn,Finset.sum_pair bc] at pn pm pt pj pv
  have hnK := h.gone
  have hmK := h.size
  have htK := h.drop
  by_cases all : r1+r2+r3 = 3
  · have sv := h.save (by
      intro D hd
      obtain ⟨r,hr⟩ := h.parameters v rows hd
      have h10 : (verts D).card = 10 := by
        rw [eq] at hd
        simp only [Finset.mem_insert,Finset.mem_singleton] at hd
        rcases hd with rfl|rfl|rfl <;> omega
      have vec : Vector D 10 7 4 := ⟨h10,by omega,by omega⟩
      exact (i.leaves D (h.a.component hd) (h.c D hd) (.inl vec)).2)
    rw [eq,Finset.sum_insert hn,Finset.sum_pair bc] at sv
    exact .inr (.inr (.inr (.inl ⟨⟨by omega,by omega,by omega⟩,by omega⟩)))
  by_cases n : r1+r2+r3 = 4
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨⟨by omega,by omega,by omega⟩,by omega⟩)))))
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨⟨by omega,by omega,by omega⟩,by omega⟩))))))

#print axioms Ternary.close
#print axioms Binary.close
end PA757.Review.Psi
