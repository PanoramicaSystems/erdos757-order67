import ThreeChoices
/- The two contacts chosen together must be leaves on the expensive side.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem ne_of_three (h : ({x,y,z}:link).card = 3) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] at h
    have : ({x,z}:link).card ≤ 2 := Finset.card_le_two
    omega
  · rintro rfl
    rw [Finset.insert_eq_of_mem (show x ∈ ({y,x}:link) by simp)] at h
    have : ({y,x}:link).card ≤ 2 := Finset.card_le_two
    omega
  rintro rfl
  rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self y)] at h
  have : ({x,y}:link).card ≤ 2 := Finset.card_le_two
  omega

theorem LowRow.lower (h : LowRow H) : 25 ≤ val H := by
  by_contra! small
  have := (h.ten (by omega)).min
  omega

namespace Pick
variable (r : Pick H A B I M x y z)
include r

theorem hx : x ∈ I := by rw [r.eqI];simp
theorem hy : y ∈ I := by rw [r.eqI];simp
theorem hz : z ∈ I := by rw [r.eqI];simp
theorem vx : x ∈ verts B := r.rev.vertices r.hx
theorem vy : y ∈ verts B := r.rev.vertices r.hy
theorem vz : z ∈ verts B := r.rev.vertices r.hz
theorem ne : x ≠ y ∧ x ≠ z ∧ y ≠ z := ne_of_three (r.eqI ▸ r.count)
theorem t : tau (del B {x,y}) = tau B := r.hold r.zero (prescribe_pair_iff.mpr r.good)

theorem total :
    val A + cost (del B {x,y}) (remark B (del B {x,y}) (pins I)) ≤
      val H + 211 - 205*(isolates B {x,y}).card - 45*((deg B x:ℤ)+deg B y) := by
  have h := cost_pair r.rev.a.inA r.vx r.vy r.ne.1 (pins I)
  dsimp only at h
  rw [r.t,show pins I x = 1 by simp [pins,r.hx],show pins I y = 1 by simp [pins,r.hy]] at h
  have := r.limit
  omega

theorem price : cost (del B {x,y}) (remark B (del B {x,y}) (pins I)) ≤ 113 := by
  have := r.total
  have := r.left.lower
  have := r.base.v
  have := one_le_deg r.vx
  have := one_le_deg r.vy
  omega

theorem iso : (isolates B {x,y}).card = 0 := by
  have sub := del_subset B {x,y}
  have := r.base.prior.nonneg (r.rev.a.mono sub) (r.rev.s.remark sub)
    ((Finset.card_le_card sub).trans_lt r.rev.lt)
  have := r.total
  have := r.left.lower
  have := r.base.v
  have := one_le_deg r.vx
  have := one_le_deg r.vy
  omega

theorem links :
    weight (del B {x,y}) (remark B (del B {x,y}) (pins I)) +
      (2 + deg B x + deg B y) = 3 + 3*(B \ del B {x,y}).card := by
  have h := loss_marks (b:=pins I) r.rev.a.inA r.vx r.vy r.ne.1 r.iso
  rw [r.rev.w,r.count,show pins I x = 1 by simp [pins,r.hx],show pins I y = 1 by simp [pins,r.hy]] at h
  omega

theorem dxdy : deg B x = 1 ∧ deg B y = 1 := by
  have := one_le_deg r.vx
  have := one_le_deg r.vy
  by_contra bad
  have dd : 3 ≤ deg B x + deg B y := by omega
  have := r.links
  have := pair_loss_le r.rev.a.inA r.ne.1
  have sub := del_subset B {x,y}
  have := (r.rev.marked.down sub).price r.base
    (Finset.ssubset_of_subset_of_ssubset sub r.rev.strict) (r.rev.s.remark sub) (by omega)
  have := r.total
  have := r.left.lower
  have := r.base.v
  omega

theorem sep : ¬ Share B x y := by
  rintro ⟨g,hg,xg,yg⟩
  have big := r.mb
  rw [r.cb.double_leaf r.rev.a.inA hg xg yg r.ne.1 r.dxdy.1 r.dxdy.2,
    Finset.card_singleton] at big
  omega

theorem gone : (B \ del B {x,y}).card = 2 := by
  have na : ¬ (adjGraph B).Adj x y := by
    intro ha
    obtain ⟨_,g,hg,xg,yg⟩ := adj_iff_incident.mp ha
    exact r.sep ⟨g,hg,xg,yg⟩
  rw [pair_loss_nonadj na r.ne.1,r.dxdy.1,r.dxdy.2]

theorem vertices_lost : verts B \ verts (del B {x,y}) = {x,y} := by
  have sb := pair_subset r.vx r.vy
  exact (Finset.eq_of_subset_of_card_le (removed_subset sb)
    (by rw [removed_count sb,r.iso,add_zero])).symm

theorem survives : z ∈ verts (del B {x,y}) := by
  by_contra h
  have := Finset.mem_sdiff.mpr ⟨r.vz,h⟩
  rw [r.vertices_lost] at this
  simp [r.ne.2.1.symm,r.ne.2.2.symm] at this

end Pick
#print axioms Pick.dxdy
end PA757.Review.Psi
