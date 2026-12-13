import PlainOrder
/- The connected case of the four-mark replacement.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

theorem Firm.off_edge (h : Firm C) (he : ({i,j,q}:link) ∈ C)
    (dq : deg C q = 1) (di : deg C i ≤ 2) (hx : x ∈ verts C) (dx : deg C x ≤ 2)
    (away : x ∉ ({i,j,q}:link)) : ¬ Incomp C q x := by
  have ne : C.card ≠ 1 := by
    intro eq
    obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp eq
    rw [Finset.mem_singleton.mp he] at away
    rw [verts_singleton] at hx
    contradiction
  exact h.avoids ne he (by simp) (by simp) (triple_ne h.allowed.inA.1 he).2.1.symm dq di hx dx away

structure MovedFour (H K R L : sys) (u v w i a j b p q : ℝ) (M : ℕ) : Prop where
  arm : Ground H K R u v w i a j b M
  four : ({i,a,j,b}:link).card = 4
  edit : Change R L {i,a,j,b} i j p q (remark K R 0)

namespace MovedFour
variable (h : MovedFour H K R L u v w i a j b p q M)
include h
theorem base : Challenge H M := h.arm.arms.h
theorem tr : Transfer H L M := by
  have n := h.arm.nv
  have := h.arm.nt
  refine ⟨h.base,?_,?_,?_⟩
  · rw [h.edit.verts_eq,Finset.card_insert_of_notMem h.edit.fresh];omega
  · rw [h.edit.card];exact h.arm.count
  rw [h.edit.tau_eq];omega

theorem cap : cost L (pins (insert p ({i,a,j,b}:link))) ≤ 172 := by
  have := h.edit.cost_bound
  have := h.arm.cost_bound
  have := h.four
  have := h.base.v
  omega

theorem away : ¬ Connected L := by
  intro c
  have n := h.tr.margin
  have m := h.edit.card
  have w := h.four
  have bill := h.arm.cost_bound
  have v := h.base.v
  have cut : ¬ CutFree L := by
    intro cf
    have := h.cap
    rw [cost_eq,h.edit.weight_eq] at this
    exact h.tr.no_leaf h.edit.allowed cf (by omega) h.edit.leaf
  obtain ⟨F,W,k⟩ := h.edit.fixed_case h.base.light h.base.prior (by omega) (by omega)
    c cut (by omega) (by omega) (by omega) (by omega) rfl
  have low : LowMarks L (pins (insert q ((insert p ({i,a,j,b}:link)).erase i))) := by
    intro x _ hx
    rcases Finset.mem_insert.mp (pins_pos.mp hx) with rfl|hx
    · exact h.edit.leaf.trans_le (by decide)
    exact h.edit.low _ (Finset.mem_of_mem_erase hx)
  by_cases two : W.card = 2
  · obtain ⟨h2,_,C,hc,sub,qc,cv,ip⟩ := k.small two
    have size := k.sp.component_card_le hc
    have rg : Regular C M := ⟨⟨k.g.a.component hc,k.sp.free C hc,by omega,by omega⟩,
      fun bad => by have := bad.min;omega⟩
    have firm : Firm C := ⟨M,h.base.prior,h.base.i,rg⟩
    obtain ⟨eC,dq⟩ := on_piece k.sp h.edit.edge (by simp) h.edit.leaf hc qc
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (({i,a,j,b}:link) \ {i,j}).card by omega)
    have no := (Finset.mem_sdiff.mp hx).2
    have qx := h.edit.away (Finset.mem_sdiff.mp hx).1
    have nx : x ∉ ({i,j,q}:link) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at no ⊢
      tauto
    have small := (isClosedIn_of_mem_comps hc).1.trans k.sp.sub
    have di := (deg_mono small i).trans (h.edit.low _ (Finset.mem_insert_of_mem h.edit.left))
    have dx := (deg_mono small x).trans
      (h.edit.low _ (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hx).1))
    exact firm.off_edge eC dq di (sub hx) dx nx (ip _ hx)
  exact h.tr.no_three (k.large two) h.edit.allowed low (by have := h.edit.shifted.2.2;omega)

end MovedFour
#print axioms MovedFour.away
end PA757.Review.Psi
