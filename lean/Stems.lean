import Spread
/- Common support deletion for Subcubic §§4–5. Last three proofs adapted from AtMostCore.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

structure Peel (H K : sys) (M : ℕ) : Prop where
  h : Challenge H M
  allowed : Allowed K
  free : CutFree K
  size : K.card + 3 = H.card
  verts_eq : (verts K).card + 1 = (verts H).card
  tau_eq : tau H = tau K + 1
  price : val K ≤ val H + 90
  centre : ∃ x, deg H x = 3 ∧ K = del H {x}

theorem Challenge.peel (h : Challenge H M) (dc : deg H c = 3) : Peel H (del H {c}) M := by
  have hx := mem_verts_of_deg_pos (show 0 < deg H c by omega)
  have n := Finset.card_erase_add_one hx
  rw [← h.after_one] at n
  have bill := h.cubic_price dc
  rw [cost_eq,h.six dc] at bill
  exact ⟨h,h.a.mono (del_subset _ _),(h.cubic_delete dc).1,
    by rw [← dc,← card_eq_card_del_add_deg],n,h.tau_one hx,by omega,c,dc,rfl⟩

theorem Peel.at21 (k : Peel H K M) (ve : Vector H 21 18 9) : Residual20 K := by
  obtain ⟨_,dx,eq⟩ := k.centre
  exact k.h.residual ve dx eq k.free

structure Stems (H K : sys) (v a b : ℝ) (M : ℕ) extends Peel H K M where
  edge : ({v,a,b}:link) ∈ K
  dv : deg K v = 1
  da : deg K a = 2
  db : deg K b = 2

structure Stripped (H K F : sys) (v a b : ℝ) (f g : link) (M : ℕ) : Prop where
  arms : Stems H K v a b M
  cut : CornerCut K F {v,a,b} f g
  af : a ∈ f
  bg : b ∈ g
  shed : Shed K F {v,a,b} (anchors F (remark K F 0)) (remark K F 0)

theorem Stems.core (h : Stems H K v a b M) :
    ∃ f g, Stripped H K (del K {a,b}) v a b f g M := by
  have m := h.h.m
  have := h.size
  have := h.h.v
  have := h.price
  obtain ⟨i,p,j,q,c⟩ := trim_cut h.h.prior h.allowed h.free (by omega) (by omega)
    h.edge h.dv h.da h.db
  exact ⟨_,_,h,c,by simp,by simp,h.h.light.shed h.h.prior h.allowed h.free (by omega)
    (by omega) (by omega) c (by simp) h.dv⟩

namespace Stripped
variable (h : Stripped H K F v a b f g M)
include h in
theorem allowed : Allowed F := h.shed.a
include h in
theorem conn : Connected F := h.shed.c
include h in
theorem enough : Sufficient F (remark K F 0) := h.shed.s
include h in
theorem count : F.card + 6 = H.card := by have := h.arms.size; have := h.shed.size;omega
include h in
theorem gone : verts K \ verts F = {v,a,b} := h.shed.gone
include h in
theorem cost_bound : cost F (remark K F 0) ≤ val H + 605 := by
  have := h.shed.bill
  have := h.arms.price
  omega
include h in
theorem nv : (verts F).card + 4 = (verts H).card := by
  have := h.shed.vertices
  have := h.arms.verts_eq
  omega
include h in
theorem nt : tau F + 3 = tau H := by have := h.arms.tau_eq;have := h.shed.drop;omega

include h in
theorem survives (hx : x ∈ verts K) (hn : x ∉ ({v,a,b} : link)) : x ∈ verts F := by
  by_contra hno
  apply hn
  rw [← h.gone]
  exact Finset.mem_sdiff.mpr ⟨hx,hno⟩

theorem marked (hx : x ∈ verts F) (he : e ∈ K \ F) (hxe : x ∈ e) :
    0 < remark K F 0 x := by
  rw [remark_apply hx,Pi.zero_apply,Nat.zero_add]
  exact one_le_deg (mem_verts_of_mem he hxe)

include h in
theorem forbidden (dx : deg K x ≤ 2) (hx : x ∈ f) (hy : x ∈ g)
    (hn : x ∉ ({v,a,b} : link)) : False := by
  have ⟨_,hf,hg⟩ := h.cut.edges
  obtain ⟨e,he,hxe⟩ := in_verts_iff.mp (h.survives (mem_verts_of_mem hf hx) hn)
  have hm : e ∈ K \ F := by
    rw [h.cut.lost]
    rcases eq_of_two_of_deg dx hf hg hx hy h.cut.distinct.2.2
      (h.cut.sub.1 he) hxe with rfl|rfl <;> simp
  exact (Finset.mem_sdiff.mp hm).2 he


end Stripped
#print axioms Stems.core
end PA757.Review.Psi
