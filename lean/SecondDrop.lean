import Transfer
/- Two opposite cubic neighbours of a degree-two point. Delete c, then a.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q s i j x y z u w l : ℝ}

structure Facing (H : sys) (M : ℕ) (v a b c d : ℝ) : Prop where
  h : Challenge H M
  dv : deg H v = 2
  first : ({v,a,b}:link) ∈ H
  second : ({v,c,d}:link) ∈ H
  ne : ({v,a,b}:link) ≠ {v,c,d}
  da : deg H a = 3
  dc : deg H c = 3
  sep : ¬ Share H a c

structure Tip (H K R : sys) (M : ℕ) (v a b : ℝ) : Prop where
  h : Challenge H M
  sub : K ⊆ H
  cf : CutFree K
  le : val K ≤ val H + 90
  n : (verts K).card + 1 = (verts H).card
  count : K.card + 3 = H.card
  cover : tau H = tau K + 1
  da : deg K a = 3
  dv : deg K v = 1
  edge : ({a,v,b}:link) ∈ K
  eq : R = del K {a}

namespace Facing
variable (r : Facing H M v a b c d)
include r
theorem swap : Facing H M v c d a b :=
  ⟨r.h,r.dv,r.second,r.first,r.ne.symm,r.dc,r.da,fun h => r.sep h.symm⟩
theorem va : v ≠ a := (triple_ne r.h.a.inA.1 r.first).1
theorem vb : v ≠ b := (triple_ne r.h.a.inA.1 r.first).2.1
theorem ab : a ≠ b := (triple_ne r.h.a.inA.1 r.first).2.2
theorem av : a ∈ verts H := mem_verts_of_mem r.first (by simp)
theorem noac : ∀ e ∈ H, a ∈ e → c ∉ e := fun _ he ha hc => r.sep ⟨_,he,ha,hc⟩
theorem tip : Tip H (del H {c}) (del H {a,c}) M v a b := by
  have hx := r.swap.av
  have h := r.h
  have m := card_eq_card_del_add_deg H c
  rw [r.dc] at m
  have n := Finset.card_erase_add_one hx
  rw [← h.after_one] at n
  have bill := h.cubic_price r.dc
  rw [cost_eq,h.six r.dc] at bill
  have d := Cross.incident_deg h.a.inA r.second (show c ∈ _ by simp) (show v ∈ _ by simp)
    r.swap.va.symm
  have hv := r.dv
  have e : ({a,v,b}:link) ∈ H := mem_of_perm r.first (fun _ => or_left_comm)
  exact ⟨h,del_subset _ _,(h.cubic_delete r.dc).1,by omega,n,m.symm,h.tau_one hx,
    (no_loss r.noac).trans r.da,by omega,
    Finset.mem_filter.mpr ⟨e,Finset.disjoint_singleton_right.mpr (r.noac _ e (by simp))⟩,
    (del_del_eq H a c).symm⟩
end Facing

namespace Tip
variable (r : Tip H K R M v a b)
include r

theorem allowed : Allowed K := r.h.a.mono r.sub
theorem small : K.card + 3 ≤ M := r.count.trans_le r.h.m
theorem cap : val K ≤ 107 := by have := r.le;have := r.h.v;omega
theorem av : AllAvail K := r.h.prior.all_free r.allowed r.cf (by have := r.small;omega)
  (by have := r.cap;omega)
theorem ha : a ∈ verts K := mem_verts_of_mem r.edge (by simp)
theorem hv : v ∈ verts K := mem_verts_of_mem r.edge (by simp)
theorem ne : a ≠ v := (triple_ne r.allowed.inA.1 r.edge).1
theorem sh : Share K a v := ⟨_,r.edge,by simp,by simp⟩
theorem ip : Incomp K a v := (leaf_incomp r.dv r.edge (by simp) (by simp) r.ne.symm).symm
theorem d4 : deg K a + deg K v = 4 := by rw [r.da,r.dv]
theorem pair : R = del K {a,v} := by
  rw [r.eq]
  ext e
  simp only [del,Finset.mem_filter,Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
  refine ⟨fun h => ⟨h.1,h.2,?_⟩,fun h => ⟨h.1,h.2.1⟩⟩
  intro ve
  exact h.2 (by rw [leaf_only r.dv r.edge (by simp) h.1 ve];simp)
theorem subR : R ⊆ K := by rw [r.eq];exact del_subset _ _
theorem sz : R.card + 3 = K.card := by
  rw [r.eq,← r.da,← card_eq_card_del_add_deg]
theorem iso : (isolates K {a,v}).card = 0 :=
  (r.h.prior.pair_data r.allowed r.cf (by have := r.small;omega) r.cap r.ha r.hv r.ip r.d4.ge).1
theorem lost : verts K \ verts R = {a,v} := by
  rw [r.pair]
  have sb := pair_subset r.ha r.hv
  exact (Finset.eq_of_subset_of_card_le (removed_subset sb)
    (by rw [removed_count sb,r.iso,add_zero])).symm
theorem n2 : (verts R).card + 2 = (verts K).card := by
  have h := Finset.card_sdiff_add_card_eq_card (verts_mono r.subR)
  rw [r.lost,Finset.card_pair r.ne] at h
  omega
theorem t : tau K = tau R + 1 := by rw [r.eq];exact (available_iff r.allowed.inA).mp (r.av _ r.ha)
theorem tr : Transfer H R M :=
  ⟨r.h,by have := r.n;have := r.n2;omega,by have := r.sz;have := r.count;omega,
    by have := r.cover;have := r.t;omega⟩
theorem price : cost R (remark K R 0) ≤ val H + 155 := by
  have := r.le
  have := r.d4
  have := (Narrow.pair r.sh).incomp r.allowed.inA r.ha r.hv r.ne r.ip
  rw [r.pair]
  omega
theorem live (hp : p ∈ verts K) (pa : p ≠ a) (pv : p ≠ v) : p ∈ verts R := by
  by_contra no
  have h := Finset.mem_sdiff.mpr ⟨hp,no⟩
  rw [r.lost] at h
  simp [pa,pv] at h

end Tip
#print axioms Facing.tip
#print axioms Tip.tr
end PA757.Review.Psi
