import ThreeBorder
/- A putative inexpensive side with three contacts.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem three_or_one (a : InA H) (c : CutFree H) (ne : H.card ≠ 1) : 3 ≤ H.card := by
  have := c.connected.1.card_pos
  by_contra! small
  obtain ⟨e,f,ef,eq⟩ := Finset.card_eq_two.mp (show H.card = 2 by omega)
  have he : e ∈ H := by rw [eq];simp
  have hf : f ∈ H := by rw [eq];simp
  have h := c.2 {e} {f} (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
    (by simp [ef]) (by rw [eq];simp)
  rw [verts_singleton,verts_singleton] at h
  have := a.1.linear e he f hf ef
  omega

theorem no_iso_min (a : InA H) (c : CutFree H) (many : H.card ≠ 1)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (ne : x ≠ y) (order : deg H x ≤ deg H y) :
    y ∈ verts (del H {x}) := by
  by_cases sh : Share H x y
  · obtain ⟨e,he,xe,ye⟩ := sh
    have dh := Cross.incident_deg a he xe ye ne
    by_contra hn
    have nz : ¬ 0 < deg (del H {x}) y := fun d => hn (mem_verts_of_deg_pos d)
    have := one_le_deg hx
    apply many
    rw [c.double_leaf a he xe ye ne (by omega) (by omega),Finset.card_singleton]
  have nq : ¬ (adjGraph H).Adj x y := by
    intro had
    obtain ⟨_,e,he,xe,ye⟩ := adj_iff_incident.mp had
    exact sh ⟨e,he,xe,ye⟩
  exact mem_verts_of_deg_pos (by rw [nonadj_deg ne nq];exact one_le_deg hy)

theorem Border.free3 (h : Border H A B I M) (ct : I.card = 3) : CutFree A :=
  h.base.free_three h.strict h.na (by rw [h.boundary,ct])

theorem Border.pos3 (h : Border H A B I M) (ct : I.card = 3) : 0 ≤ val A :=
  h.base.prior _ h.a (h.free3 ct) h.lt

theorem Border.cost3 (h : Border H A B I M) (ct : I.card = 3) :
    cost A (pins I) = val A + 45 := by rw [cost_eq,h.w,ct];ring

theorem Border.no_saving (h : Border H A B I M) (ct : I.card = 3) : tau H = tau A + tau B := by
  have b0 := h.bill
  rw [h.cost3 ct,h.rev.cost3 ct,ct] at b0
  have := h.pos3 ct
  have := h.rev.pos3 ct
  have := h.base.v
  have := h.t
  omega

structure Cheap (H A B : sys) (I : link) (M : ℕ) : Prop extends Border H A B I M where
  count : I.card = 3
  lowval : val A ≤ 51

namespace Cheap
variable (r : Cheap H A B I M)
include r

theorem ca : CutFree A := r.free3 r.count
theorem cb : CutFree B := r.rev.free3 r.count
theorem zero : tau H = tau A + tau B := r.no_saving r.count
theorem af : AllAvail A := r.base.prior.all_free r.a r.ca r.lt.le (by have := r.lowval;omega)
theorem cold_all (hx : x ∈ I) : ¬ Available B x := r.cold r.zero (r.af _ (r.vertices hx))

theorem ma : 3 ≤ A.card := by
  apply three_or_one r.a.inA r.ca
  intro one
  obtain ⟨e,eq⟩ := Finset.card_eq_one.mp one
  have h3 := r.a.inA.1.card3 _ (show e ∈ A by rw [eq];simp)
  have v := r.lowval
  rw [eq,value_single h3] at v
  omega

theorem mb : 3 ≤ B.card := by
  apply three_or_one r.rev.a.inA r.cb
  intro one
  obtain ⟨e,eq⟩ := Finset.card_eq_one.mp one
  have h3 := r.rev.a.inA.1.card3 _ (show e ∈ B by rw [eq];simp)
  have v : val B = 52 := by rw [eq,value_single h3]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < I.card by rw [r.count];simp)
  exact r.cold_all hx (r.base.prior.all_free r.rev.a r.cb r.rev.lt.le (by omega)
    _ (r.rev.vertices hx))

theorem margins : A.card + 2 < M ∧ B.card + 2 < M := by
  have := r.m
  have := r.ma
  have := r.mb
  have := r.base.m
  omega

theorem limit : val A + cost B (pins I) ≤ val H + 621 := by
  have b0 := r.bill
  rw [r.cost3 r.count,r.count,r.zero] at b0
  omega

theorem ceiling : cost B (pins I) ≤ 638 := by
  have := r.pos3 r.count
  have := r.limit
  have := r.base.v
  omega

end Cheap
#print axioms Cheap.margins
end PA757.Review.Psi
