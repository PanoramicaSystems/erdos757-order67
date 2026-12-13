import MissingLeaf
/- Regular components on both sides of a four-position replacement.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

namespace MovedFour
variable (h : MovedFour H K R L u v w i a j b p q M)
  (side : Divided R L D B {i,a,j,b} i j p q (remark K R 0))
include h side
theorem firm_pair (keep : J H ≤ J K) :
    Firm D ∧ Firm B ∧ (D.card ≠ 1 ∨ B.card ≠ 1) := by
  have size := h.tr.margin
  have := h.edit.card
  have cap := h.cap
  have he := h.base.prior
  have inp := h.base.i
  have s : Sides L D B := ⟨h.edit.allowed.inA,side.pair,side.distinct⟩
  obtain ⟨cd,cb,hd,hb,vd,vb⟩ := side.limits he h.base.light (by omega) (by omega) cap
  have rd : RowPair D := ⟨h.edit.allowed.component s.ha,cd,hd,vd⟩
  have rb : RowPair B := ⟨h.edit.allowed.component s.hb,cb,hb,vb⟩
  have sr : Vector B 10 7 4 → J H ≤ J D + J B := by
    intro t
    obtain ⟨x,hx,xb⟩ := side.other
    have dx := side.low_for side.hb (Finset.mem_insert_of_mem hx)
    have dp := side.low_for side.hb (Finset.mem_insert_self p _)
    have ip := side.no_both_b he (by omega) (by omega) hx
    rcases inp.ten B rb.a cb t p side.inp x xb ip with leaf|leaf
    · have sh := inp.close B rb.a cb (.inl t) p side.inp x xb dp dx ip
      exact keep.trans (h.strict s rb t leaf (.inr (.inr (h.ineligible side hx xb sh))))
    exact keep.trans (h.strict s rb t leaf (.inr (.inl hx)))
  have sl : Vector D 10 7 4 → J H ≤ J B + J D :=
    fun t => keep.trans (h.strict s.rev rd t side.q_leaf (.inl side.fresh))
  have := side.sum
  have := h.arm.cost_bound
  have last : Vector H 21 18 9 → EightTen D B → ¬ Guard21 := by
    intro ve et test
    exact test.exclude _ (h.arm.arms.at21 ve) (.swap h.arm.cut h.four side cap rd rb et)
  exact ⟨⟨M,he,inp,h.tr.regular s rd rb (by omega) sr last⟩,
    ⟨M,he,inp,h.tr.regular s.rev rb rd (by omega) sl (fun ve et => last ve et.rev)⟩,h.tr.both_large rd rb s⟩

theorem leftout (firm : Firm D) (hx : x ∈ ({i,a,j,b}:link)) (xi : x ≠ i) (xj : x ≠ j) :
    x ∈ verts B := by
  have s : Sides L D B := ⟨h.edit.allowed.inA,side.pair,side.distinct⟩
  rcases s.either (side.kept (side.residue.sub hx)) with hd|hb
  · have qx := side.away hx
    have out : x ∉ ({i,j,q}:link) := by simp [xi,xj,Ne.symm qx]
    have di := side.low_for side.hd (Finset.mem_insert_of_mem side.left)
    have dx := side.low_for side.hd (Finset.mem_insert_of_mem hx)
    have := h.arm.count
    have := h.base.m
    have := h.cap
    exact (firm.off_edge side.inD side.q_leaf di hd dx out
      (side.no_both_d h.base.prior (by omega) (by omega) hx)).elim
  exact hb

end MovedFour

structure PlainCase (H R L D B : sys) (x u v w i a j b p q : ℝ) (M : ℕ) : Prop where
  source : Plain H M x u v w
  arm : Ground H (del H {x}) R u v w i a j b M
  pieces : Divided R L D B {i,a,j,b} i j p q (remark (del H {x}) R 0)
  left : Firm D
  right : Firm B
  many : D.card ≠ 1 ∨ B.card ≠ 1

theorem Plain.layout (h : Plain H M x u v w) :
    ∃ R L D B i a j b p q, PlainCase H R L D B x u v w i a j b p q M := by
  obtain ⟨R,_,_,_,_,g⟩ := h.prepare
  obtain ⟨i,a,j,b,p,k,he⟩ := g.order (h.four g)
  obtain ⟨q,L,t⟩ := k.residue.replace (by simp) (by simp) he
  have z : MovedFour H (del H {x}) R L u v w i a j b p q M := ⟨k,h.four k,t⟩
  obtain ⟨D,B,side⟩ := t.parts z.away (h.four k).le
  obtain ⟨d,b',n⟩ := z.firm_pair side (h.min.keep_pack h.dx)
  exact ⟨R,L,D,B,i,a,j,b,p,q,h,k,side,d,b',n⟩

#print axioms Plain.layout
end PA757.Review.Psi
