import PickSplit
/- A three-contact side costs at least 52. Every component needs three marks.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem MarkedIn.sum (r : MarkedIn H T b) (h : Challenge H M) (sub : T ⊂ H) :
    (comps T).card * 3 ≤ weight T b := by
  have all : ∀ C ∈ comps T, 3 ≤ weight C b := fun _ hc =>
    (r.piece hc).three h
      (Finset.ssubset_of_subset_of_ssubset (isClosedIn_of_mem_comps hc).1 sub)
      (nonempty_of_mem_comps hc)
  have := Finset.sum_le_sum (s:=comps T) all
  rwa [Finset.sum_const,smul_eq_mul,sum_weight_comps (h.a.mono sub.1).inA] at this

theorem MarkedIn.connected (r : MarkedIn H T b) (h : Challenge H M) (sub : T ⊂ H)
    (ne : T.Nonempty) (w : weight T b ≤ 5) : Connected T := by
  have a := (h.a.mono sub.1).inA
  have := r.sum h sub
  have nz := one_le_ncomp a.edges_nonempty ne
  apply connected_of_ncomp a
  rw [ncomp_eq_card_comps] at nz ⊢
  omega

theorem Cheap.impossible (r : Cheap H A B I M) : False := by
  obtain ⟨x,y,z,p⟩ := r.select
  obtain ⟨U,V,e,f,k⟩ := p.split
  have sub := del_subset B {x,y}
  have count := (r.rev.marked.down sub).sum r.base
    (Finset.ssubset_of_subset_of_ssubset sub r.rev.strict)
  rw [k.parts.sides.pair,Finset.card_pair k.parts.sides.ne,k.parts.w] at count
  omega

theorem Challenge.border52 (h : Challenge H M) (sub : T ⊂ H) (ne : T.Nonempty)
    (w : (border H T).card ≤ 3) : 52 ≤ val T := by
  by_contra! low
  have r : Border H T (H \ T) (border H T) M :=
    ⟨h,ne,Finset.sdiff_nonempty.mpr sub.2,Finset.disjoint_sdiff,
      by rw [Finset.union_comm,Finset.sdiff_union_of_subset sub.1],rfl⟩
  exact Cheap.impossible (H:=H) (B:=H \ T) (I:=border H T) (M:=M) (A:=T)
    ⟨r,le_antisymm w (h.width sub ne),by omega⟩

theorem MarkedIn.at_three (r : MarkedIn H T b) (h : Challenge H M) (sub : T ⊂ H)
    (ne : T.Nonempty) (w : weight T b ≤ 3) : CutFree T ∧ 52 ≤ val T := by
  have cap := r.bound.trans w
  exact ⟨h.free_three sub ne cap,h.border52 sub ne cap⟩

theorem MarkedIn.cost90 (r : MarkedIn H T b) (h : Challenge H M) (sub : T ⊂ H)
    (ne : T.Nonempty) (s : Sufficient T b) :
    90 ≤ cost T b ∧ (weight T b ≤ 3 → 97 ≤ cost T b) := by
  by_cases w : weight T b ≤ 3
  · have := (r.at_three h sub ne w).2
    have := r.three h sub ne
    rw [cost_eq]
    omega
  exact ⟨r.price h sub s (by omega),fun ww => (w ww).elim⟩
#print axioms Challenge.border52
#print axioms MarkedIn.cost90
end PA757.Review.Psi
