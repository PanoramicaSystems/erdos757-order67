import Across
/- A marked atom excludes equality when the central point is lost.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

theorem HubAt.marked_leaf (hub : HubAt B m z) (i : LocalInput) (r : RowPair B)
    (t : Vector B 10 7 4) (s : Sufficient R m) (hb : B ∈ comps R) :
    ∃ x ∈ verts B, 0 < m x ∧ deg B x = 1 := by
  obtain ⟨u,hu,w,hw,ne⟩ := component_two_anchors s hb
  have ex : ∃ y ∈ anchors B m, y ≠ z := by
    by_cases eq : u = z
    · exact ⟨w,hw,by rw [← eq];exact ne.symm⟩
    exact ⟨u,hu,eq⟩
  obtain ⟨y,hy,ny⟩ := ex
  obtain ⟨hy,yy⟩ := mem_anchors.mp hy
  rcases i.ten _ r.a r.c t _ hub.hx _ hy (hub.ip _ hy yy ny) with dx | dy
  · exact ⟨z,hub.hx,hub.bx,dx⟩
  exact ⟨y,hy,yy,dy⟩

namespace Facing
variable (h : Facing H M v a b c d)
include h

theorem keep (p : Pack H T) (hx : x ∈ T) (ne : x ≠ v) : x ∈ verts (del H {a,c}) := by
  have dx := (p.yes _ hx).low
  have hc : x ∈ verts (del H {c}) := by
    rw [h.h.after_one]
    exact Finset.mem_erase.mpr ⟨by intro eq;subst x;have := h.dc;omega,p.sub hx⟩
  exact h.tip.live hc (by intro eq;subst x;have := h.da;omega) ne

theorem far (p : Pack H T) (hv : v ∈ T) (hx : x ∈ T)
    (hr : x ∈ verts (del H {a,c})) (mx : 0 < remark (del H {c}) (del H {a,c}) 0 x) :
    False := by
  rw [remark_apply hr,Pi.zero_apply,zero_add,deg_mem_iff] at mx
  obtain ⟨e,he,xe⟩ := in_verts_iff.mp mx
  rw [h.tip.eq] at he
  have sh : Share H x a :=
    ⟨e,h.tip.sub (Finset.mem_sdiff.mp he).1,xe,Cross.removed_mem he⟩
  have eq := p.apart _ hx _ hv _ sh (h.tip.sh.symm.mono h.tip.sub)
  have l := h.tip.lost
  have gone : v ∈ verts (del H {c}) \ verts (del H {a,c}) := by rw [l];simp
  exact (Finset.mem_sdiff.mp gone).2 (eq ▸ hr)

theorem strict (s : Sides (del H {a,c}) A B) (row : RowPair B)
    (sf : Sufficient (del H {a,c}) (remark (del H {c}) (del H {a,c}) 0))
    (hub : HubAt B (remark (del H {c}) (del H {a,c}) 0) z)
    (t : Vector B 10 7 4) : J H ≤ J A + J B := by
  obtain ⟨T,p,sz⟩ := best H
  have sub : del H {a,c} ⊆ H := del_subset _ _
  by_cases hv : v ∈ T
  · obtain ⟨y,hy,my,dy⟩ := hub.marked_leaf h.h.i row t sf s.hb
    have u := (h.h.i.leaves _ row.a row.c (.inl t)).2
    have bound : T \ verts A ⊆ {v} := by
      intro x hx
      obtain ⟨hx,na⟩ := Finset.mem_sdiff.mp hx
      rw [Finset.mem_singleton]
      by_contra ne
      have hr := h.keep p hx ne
      have hb := (s.either hr).resolve_left na
      have eq := u y dy x ((p.yes _ hx).restrict (s.rev.sub.trans sub) hb)
      subst x
      exact h.far p hv hx hr my
    have := Finset.card_le_card bound
    rw [Finset.card_singleton] at this
    have := pack_loss p (s.sub.trans sub)
    have := u.max dy
    omega
  have keep : T ⊆ verts (del H {a,c}) := fun _ hx => h.keep p hx (fun eq => hv (eq ▸ hx))
  have g := p.restrict sub
  rw [Finset.inter_eq_left.mpr keep] at g
  exact sz ▸ g.le.trans s.j

theorem firms (k : FiveSides (del H {a,c}) A B (remark (del H {c}) (del H {a,c}) 0) z e f)
    (sp : Spans A B f)
    (eq : linkDemands (del H {c}) (del H {a,c}) = FiveList z e f) : Firm A ∧ Firm B ∧ (A.card ≠ 1 ∨ B.card ≠ 1) := by
  have := h.tip.tr.margin
  have := h.tip.price
  have := h.h.v
  have r := k.both h.h.prior h.h.light (by omega) (by omega) (by omega) sp
  have := r.price
  obtain ⟨ha,_,_,hb⟩ := k.hubs sp
  have last : Vector H 21 18 9 → EightTen A B → ¬ Guard21 := by
    intro vec et test
    have res := h.h.residual vec h.dc rfl h.tip.cf
    exact test.exclude _ res (.direct h.tip.subR h.tip.lost h.tip.dv k sp eq r.left r.right et)
  exact ⟨⟨M,h.h.prior,h.h.i,h.tip.tr.regular r.sides r.left r.right (by omega)
    (h.strict r.sides r.right k.s hb) last⟩,
    ⟨M,h.h.prior,h.h.i,h.tip.tr.regular r.sides.rev r.right r.left (by omega)
    (h.strict r.sides.rev r.left k.s ha) (fun ve et => last ve et.rev)⟩,h.tip.tr.both_large r.left r.right r.sides⟩
end Facing

#print axioms Facing.firms
end PA757.Review.Psi
