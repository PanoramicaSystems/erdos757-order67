import Finish17
/- There is a degree-two point not next to any leaf. Removing it keeps all seven other points.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

structure Octet (K : sys) : Prop where
  a : Allowed K
  c : CutFree K
  v : Vector K 8 5 3

namespace Octet
variable (h : Octet K)
include h

theorem alone (dx : deg K x = 3) (dy : deg K y = 3) : x = y := by
  by_contra ne
  have := Rings.one_loss h.a.inA.1 ne
  have := h.v.edges
  have := card_eq_card_del_add_deg K x
  have := card_eq_card_del_add_deg (del K {x}) y
  have cov : IsTransversal (del (del K {x}) {y}) ∅ := by
    rw [Finset.card_eq_zero.mp (show (del (del K {x}) {y}).card = 0 by omega)]
    simp [IsTransversal]
  have := tau_le_card cov
  rw [Finset.card_empty] at this
  have := tau_le_tau_del_add_one (h.a.inA.mono (del_subset K {x})).edges_nonempty y
  have := tau_le_tau_del_add_one h.a.inA.edges_nonempty x
  have := h.v.cover
  omega

theorem point : ∃ x ∈ verts K, deg K x = 2 ∧ (verts (del K {x})).card = 7 := by
  let C := (verts K).filter fun x => deg K x = 3
  have cn : C.card ≤ 1 := Finset.card_le_one.mpr (fun _ hx _ hy =>
    h.alone (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have sum : ∀ x ∈ verts K, (if deg K x = 1 then 1 else 0) + deg K x =
      (if deg K x = 3 then 1 else 0) + 2 := by
    intro x hx
    have := one_le_deg hx
    have := h.a.subcubic x
    split_ifs <;> omega
  have card := Finset.sum_congr rfl sum
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole,
    sum_deg_eq h.a.inA.1,Finset.sum_const,smul_eq_mul,h.v.verts,h.v.edges] at card
  simp only [Nat.cast_id] at card
  have ln : (leaves K).card ≤ 2 := by unfold C at cn; unfold leaves; omega
  let L := (leaves K).biUnion (nbd K)
  have lm : L.card ≤ 6 := by
    have lt : ∀ y ∈ leaves K, (nbd K y).card ≤ 3 := by
      intro y hy
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hy
      rw [nbd_size h.a.inA ha,hb]
    have le := Finset.card_biUnion_le.trans (Finset.sum_le_sum lt)
    rw [Finset.sum_const,smul_eq_mul] at le
    unfold L
    omega
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp (show ¬ verts K ⊆ C ∪ L by
    intro sub
    have := Finset.card_le_card sub
    have := Finset.card_union_le C L
    have := h.v.verts
    omega)
  have nc : deg K x ≠ 3 := fun d => hx' (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,d⟩))
  have no (y : ℝ) (hy : y ∈ verts K) (d : deg K y = 1) (sh : Share K y x) : False :=
    hx' (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_,Finset.mem_filter.mpr ⟨hy,d⟩,mem_nbd.mpr sh⟩))
  have dx : deg K x = 2 := by
    have := one_le_deg hx
    have := h.a.subcubic x
    have : deg K x ≠ 1 := fun d => no _ hx d (Share.self hx)
    omega
  have eq : verts (del K {x}) = (verts K).erase x := by
    ext y
    refine ⟨fun hy => Finset.mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp
      (disjoint_verts_del K {x}) hy (Finset.mem_singleton.mpr e),verts_mono (del_subset _ _) hy⟩,?_⟩
    intro hy
    obtain ⟨ne,hy⟩ := Finset.mem_erase.mp hy
    have := one_le_deg hy
    apply mem_verts_of_deg_pos
    by_cases adj : (adjGraph K).Adj x y
    · have sh : Share K x y := (adj_iff_incident.mp adj).2
      have := Rings.one_loss h.a.inA.1 ne.symm
      have : deg K y ≠ 1 := fun d => no y hy d sh.symm
      omega
    rw [Cycles.nonneighbor_loss ne.symm adj]
    omega
  exact ⟨x,hx,dx,by rw [eq,Finset.card_erase_of_mem hx,h.v.verts]⟩

end Octet
#print axioms Octet.point
end PA757.Review.Tables
