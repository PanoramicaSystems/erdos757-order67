module

public import ColdSpokes
public import AnchorHome

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Independent old leaves and the triple incompatibility obstruction.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F : System α} {b : α → ℕ}
  {x y z w p q r : α} {M L : ℕ}

theorem ColdCore.apart (h : ColdCore H b M L) (he : Earlier α M)
    (hLeaf : ∀ x ∈ anchors H b, deg H x = 1) :
    ∀ x ∈ anchors H b, ∀ y ∈ anchors H b, ¬ (adjGraph H).Adj x y := by
  intro x hx y hy hadj
  obtain ⟨hne,e,heH,hxe,hye⟩ := adj_iff_incident.mp hadj
  have hxH := anchors_vertices hx
  have bx := (mem_anchors.mp hx).2
  have by' := (mem_anchors.mp hy).2
  have dx := hLeaf x hx
  have dy := hLeaf y hy
  have iy := leaf_isolated dy heH hye hxe hne.symm
  have hi : 1 ≤ (isolates H {x}).card := Finset.card_pos.mpr ⟨y,iy⟩
  have hc := h.conn.single_count h.allowed.inA hxH
  have hs := del_strict hxH
  have hsize := Finset.card_lt_card hs
  have hm := h.size
  have he0 := he.excess_nonneg (h.allowed.mono hs.1) (h.enough.remark hs.1) (by omega)
  rw [Excess_eq] at he0
  have hX := Finset.singleton_subset_iff.mpr hxH
  have hu := U_del h.allowed.inA h.conn hX
  have ht := tau_del_of_forced h.allowed.inA.edges_nonempty (y := x)
    (fun T hT hxT => h.bad x hx ⟨T,hT,hxT⟩)
  rw [Finset.card_singleton, single_loss_eq,dx] at hu
  have hxy : ({x,y} : Finset α) ⊆ verts H \ verts (del H {x}) :=
    Finset.insert_subset_iff.mpr ⟨(removed_subset hX) (by simp),
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp iy).1⟩
  have hcost := Finset.sum_le_sum_of_subset (f := fun v => b v + deg H v) hxy
  rw [Finset.sum_pair hne] at hcost
  have hw := weight_remark_balance h.allowed.inA hs.1 b
  rw [h.count, single_loss_eq, dx] at hw
  have := h.upper
  omega

theorem SmallTools.no_triangle_two (ht : SmallTools α M L) (hl : Low α M L)
    (he : Earlier α M) (ha : Allowed H) (hc : Connected H) (hb : Sufficient H b)
    (hm : H.card + 3 ≤ M) (hn : H.card + 3 ≤ L) (hu : Excess H b ≤ 2)
    (hd : ∀ x ∈ anchors H b, deg H x ≤ 2)
    (ap : p ∈ anchors H b) (aq : q ∈ anchors H b) (ar : r ∈ anchors H b)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ipq : Incomp H p q) (ipr : Incomp H p r) (iqr : Incomp H q r) : False := by
  have hb' : Sufficient H (restrictMarks H b) :=
    hb.closed ⟨Finset.Subset.refl _,fun _ h _ => h⟩
  obtain ⟨G,hg,hp⟩ := ht.home hl he ha hc hb' hm hn (by omega) hd (anchors_vertices ap)
  obtain ⟨hq,ipq'⟩ := hg.lift hp ap aq ipq
  obtain ⟨hr,ipr'⟩ := hg.lift hp ap ar ipr
  have iqr' := (hg.lift hq aq ar iqr).2
  have hcost := hg.triangle hp hq hr ipq' ipr' iqr'
  have hsub : ({p,q,r} : Finset α) ⊆ anchors G b := by
    rw [Finset.insert_subset_iff,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨mem_anchors.mpr ⟨hp,(mem_anchors.mp ap).2⟩,
      mem_anchors.mpr ⟨hq,(mem_anchors.mp aq).2⟩,mem_anchors.mpr ⟨hr,(mem_anchors.mp ar).2⟩⟩
  have hcount := (Finset.card_le_card hsub).trans (anchors_card_le _ _)
  rw [Finset.card_eq_three.mpr ⟨p,q,r,hpq,hpr,hqr,rfl⟩] at hcount
  have := hg.budget
  omega

structure ColdStar (H F : System α) (b : α → ℕ) (M L : ℕ) (w x p y q z r : α) : Prop where
  core : ColdCore H b M L
  leaves : ∀ t ∈ anchors H b, deg H t = 1
  star : Star3 H w x p y q z r
  old : anchors H b = {x,y,z}
  partner : ({p,q,r} : Finset α) ∈ H
  residual : F = del H {w}

end PA757
