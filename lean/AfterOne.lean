import BorderThreeEnd
/- Any point deletion under the auxiliary hypotheses, then the cubic cost.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

namespace Challenge
variable (h : Challenge H M)
include h

theorem after_one (x : ℝ) : verts (del H {x}) = (verts H).erase x := by
  ext y
  constructor
  · intro hy
    exact Finset.mem_erase.mpr ⟨fun eq => Finset.disjoint_left.mp (disjoint_verts_del H {x}) hy
      (Finset.mem_singleton.mpr eq),verts_mono (del_subset H {x}) hy⟩
  intro hy
  obtain ⟨ne,hv⟩ := Finset.mem_erase.mp hy
  have := h.min_deg hv
  apply mem_verts_of_deg_pos
  by_cases adj : (adjGraph H).Adj x y
  · obtain ⟨_,e,he,xe,ye⟩ := adj_iff_incident.mp adj
    have := Cross.incident_deg h.a.inA he xe ye ne.symm
    omega
  rw [nonadj_deg ne.symm adj]
  omega

theorem lost_one (hx : x ∈ verts H) : verts H \ verts (del H {x}) = {x} := by
  rw [h.after_one]
  ext y
  simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_singleton]
  grind

theorem tau_one (hx : x ∈ verts H) : tau H = tau (del H {x}) + 1 :=
  (available_iff h.a.inA).mp (h.avail _ hx)

theorem after_avail (hx : x ∈ verts H) : AllAvail (del H {x}) := by
  intro y hy
  obtain ⟨ne,hv⟩ := Finset.mem_erase.mp (h.after_one x ▸ hy : y ∈ (verts H).erase x)
  obtain ⟨T,ht,t⟩ := prescribe_pair_iff.mpr (h.clear.2 _ hx _ hv)
  have xt := t (show x ∈ ({x,y}:link) by simp)
  have yt := t (show y ∈ ({x,y}:link) by simp)
  refine ⟨T.erase x,⟨?_,?_⟩,Finset.mem_erase.mpr ⟨ne,yt⟩⟩
  · intro e he
    obtain ⟨p,hp⟩ := ht.1 _ (del_subset H {x} he)
    obtain ⟨pe,pt⟩ := Finset.mem_inter.mp hp
    exact ⟨p,Finset.mem_inter.mpr ⟨pe,Finset.mem_erase.mpr ⟨fun eq =>
      Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 pe (Finset.mem_singleton.mpr eq),pt⟩⟩⟩
  have := h.tau_one hx
  have := ht.2
  have := Finset.card_erase_add_one xt
  omega

theorem six (dx : deg H x = 3) : weight (del H {x}) (remark H (del H {x}) 0) = 6 := by
  have hx : x ∈ verts H := mem_verts_of_deg_pos (by omega)
  have w := weight_remark_balance h.a.inA (del_subset H {x}) 0
  rw [h.lost_one hx, Finset.sum_singleton, single_loss_eq, dx,wz,Pi.zero_apply] at w
  omega

theorem keep_pack (dx : deg H x = 3) : J H ≤ J (del H {x}) := by
  obtain ⟨X,p,eq⟩ := best H
  have sub : X ⊆ verts (del H {x}) := by
    rw [h.after_one]
    intro y hy
    refine Finset.mem_erase.mpr ⟨?_,p.sub hy⟩
    rintro rfl
    have := (p.yes y hy).low
    omega
  have ps := p.restrict (del_subset H {x})
  rw [Finset.inter_eq_left.mpr sub] at ps
  exact eq.symm.trans_le ps.le

theorem cubic_price (dx : deg H x = 3) :
    cost (del H {x}) (remark H (del H {x}) 0) ≤ val H + 270 := by
  have hx : x ∈ verts H := mem_verts_of_deg_pos (by omega)
  have n := Finset.card_erase_add_one hx
  rw [← h.after_one] at n
  have m := card_eq_card_del_add_deg H x
  have t := h.tau_one hx
  have := h.keep_pack dx
  rw [val_eq,cost,h.six dx]
  omega

end Challenge
#print axioms Challenge.cubic_price
end PA757.Review.Psi
