import Outer
/- Degree counts and the nine-point base of the auxiliary induction.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

noncomputable def lowPts (H : sys) := (verts H).filter fun x => deg H x = 2

@[simp] theorem mem_lowPts : x ∈ lowPts H ↔ deg H x = 2 := by
  simp only [lowPts,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨mem_verts_of_deg_pos (by omega),h⟩⟩

namespace Challenge
variable (h : Challenge H M)
include h

theorem count : (lowPts H).card + 3*H.card = 3*(verts H).card := by
  have tot : ∀ x ∈ verts H, (if deg H x = 2 then 1 else 0) + deg H x = 3 := by
    intro x hx
    rcases h.degCases hx with d|d <;> simp [d]
  have he := Finset.sum_congr rfl tot
  rw [Finset.sum_add_distrib,Finset.sum_boole,sum_deg_eq h.a.inA.1,Finset.sum_const,smul_eq_mul] at he
  simpa only [lowPts,Nat.cast_id,Nat.mul_comm] using he

theorem eligible_low (hx : Eligible H x) : deg H x = 2 := le_antisymm hx.low (h.min_deg hx.mem)

theorem nine (vec : Vector H 9 8 4) : J H = 0 := by
  apply J_zero
  intro x hx
  have dx := h.eligible_low hx
  have n := vec.verts
  have m := vec.edges
  have count := h.count
  have a := h.a.inA
  have big := nbd_size a hx.mem
  have ex : ∃ y ∈ nbd H x, y ∉ lowPts H := by
    by_contra! no
    have := Finset.card_le_card (show nbd H x ⊆ lowPts H from fun _ hy => no _ hy)
    omega
  obtain ⟨y,hy,ny⟩ := ex
  have dy := (h.degCases (nbd_sub hy)).resolve_left (fun d => ny (mem_lowPts.mpr d))
  obtain ⟨e,he,xe,ye⟩ := mem_nbd.mp hy
  obtain ⟨f,hf,xf,ne⟩ := exists_other_edge dx he xe
  obtain ⟨z,p,xz,_,_,eq⟩ := exists_eq_triple (a.1.card3 _ hf) xf
  have zf : z ∈ f := by rw [eq];simp
  have := h.min_deg (mem_verts_of_mem hf zf)
  have yx : y ≠ x := by intro eq;rw [eq] at dy;omega
  have := hx.neighbour a he hf ne.symm xe xf ye yx zf xz.symm
  omega

theorem slack : -1 ≤ Num.b (verts H).card H.card (tau H) := by
  have := h.less
  have := subcubic_bound H h.a.inA h.a.subcubic
    (h.a.noncubic H (Finset.Subset.refl _) h.c.connected.1) h.c
  unfold U at this
  rw [h.c.ncomp_eq_one h.a.inA] at this
  unfold Num.b
  omega

theorem large : 9 < (verts H).card := by
  by_contra! small
  have minD := h.two_bound
  have maxD := h.less
  have j := J_nbd_five h.a.inA h.clear.1
  have v := h.v
  rw [val_z] at v
  obtain ⟨n,m,t⟩ := Num.low_independent (by omega) (by omega) (by omega) (by omega)
    (by omega) v h.s h.slack
  have vec : Vector H 9 8 4 := ⟨by omega,by omega,by omega⟩
  apply h.fail
  exact ⟨by rw [val_eq,vec.verts,vec.edges,vec.cover,h.nine vec];decide,.inl vec,
    fun a => by have := a.verts;omega,fun a => by have := a.verts;omega,
    fun a => by have := a.verts;omega, fun a => by have := a.verts;omega⟩

theorem multiple : H.card ≠ 1 := by have := h.large;have := h.two_bound; omega

theorem critical (hf : f ∈ H) : tau (H.erase f) < tau H := by
  have hs := Finset.erase_ssubset hf
  have hw := weight_remark_le h.a.inA hs.1 0
  rw [wz,Finset.card_sdiff_of_subset hs.1] at hw
  have hl := Finset.card_lt_card hs
  have m := h.m
  have hm := Finset.card_erase_add_one hf
  have hn := Finset.card_le_card (verts_mono hs.1)
  have hj := J_loss hs.1
  rw [Finset.card_sdiff_of_subset (verts_mono hs.1)] at hj
  have he := h.prior.nonneg (h.a.mono hs.1) (h.c.remark hs) (by omega)
  have v := h.v
  rw [val_eq] at v
  unfold cost at he
  omega

/-- Matching argument following CubicExists in the supplied chain,
    now using criticality at the new threshold and the even edge count. -/
theorem cubic : ∃ x, deg H x = 3 := by
  by_contra! no
  have hd : ∀ v, deg H v ≤ 2 := fun v => by have := h.a.subcubic v; have := no v;omega
  have ha := h.a.inA
  have hn := ha.edges_nonempty
  have hc := h.c.ncomp_eq_one ha
  have hm : ∀ f ∈ H, ∃ X, IsMaxMatching H X ∧ Disjoint f X := by
    intro f hf
    have hs := Finset.erase_subset f H
    obtain ⟨T,hT,-⟩ := exists_tauSet (ha.mono hs).edges_nonempty
    have hd' := fun v => (PA757.deg_mono hs v).trans (hd v)
    obtain ⟨X,hX,hcard⟩ := exists_matching_of_transversal hd' hT.1
    obtain ⟨hXH,hdisj⟩ := hX.of_erase hd hf
    refine ⟨X,⟨hXH,?_⟩,hdisj⟩
    intro Y hY
    have := tau_add_card_le hn hY
    have := h.critical hf
    have := Finset.card_erase_add_one hf
    have := hT.2
    omega
  have hr : ∀ f ∈ H, ∀ g ∈ H, (lineGraph H).Reachable f g :=
    fun f hf g hg => lineGraph_reachable hc hf hg (hn f hf) (hn g hg)
  obtain ⟨f,hf⟩ := h.c.connected.1
  obtain ⟨X,hX,dis⟩ := hm _ hf
  have := card_missed_le_one hd hm hr hX
  have := card_missed_add hX.1
  have := Finset.card_pos.mpr (show (missed H X).Nonempty from
    ⟨f,Finset.mem_filter.mpr ⟨hf,dis⟩⟩)
  have eq : lowPts H = verts H := Finset.filter_eq_self.mpr
    (fun _ hv => le_antisymm (hd _) (h.min_deg hv))
  have count := h.count
  rw [eq] at count
  omega

end Challenge
#print axioms Challenge.cubic
#print axioms Challenge.large
end PA757.Review.Psi
