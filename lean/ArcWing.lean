import ArcClose
/- CycleWing for an ordinary arc, using the distance-two property of exceptional points.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys}
  {x y z w u v a b c d p q r t : ℝ} {e f g : link}

theorem Frame.other_cubic (s : Frame H) (o : Outer H x a b) (he : e ∈ H)
    (hxe : x ∈ e) (hne : ({x,a,b} : link) ≠ e)
    (hye : y ∈ e) : deg H y = 3 := by
  rcases s.degs he hye with d | d
  · obtain ⟨z,u,rfl,o'⟩ := s.label (o.never s ⟨e,he,hxe,hye⟩) d he hye
    have eq : z = x := by
      by_contra h
      exact o'.not_mem o.dx h hxe
    subst z
    exact (hne (s.unique_outer o o')).elim
  · exact d

/-- The two core edges accompanying an outer edge at the first of two
consecutive labels. -/
structure Wing (H : sys) (x y : ℝ) where
  a : ℝ
  h : ℝ
  p : ℝ
  u : ℝ
  v : ℝ
  outside : Outer H x a h
  arc : Arc H x a y
  near : {x,y,p} ∈ H
  far : {x,u,v} ∈ H
  diff : ({x,y,p} : link) ≠ {x,u,v}
  dp : deg H p = 3
  du : deg H u = 3
  dv : deg H v = 3

theorem Frame.wing (s : Frame H) (h : Next H x y) : Nonempty (Wing H x y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,o⟩ := ha.left
  obtain ⟨hne,e,he,hx,hy⟩ := adj_iff_incident.mp (s.consecutive ha)
  obtain ⟨p,-,-,rfl⟩ := exists_third s.L he hx hy hne
  obtain ⟨u,v,hf,hn,hd⟩ := exists_third_edge s.L o.dx o.edge he (by simp) hx
  exact ⟨⟨a,b,p,u,v,o,ha,he,hf,hd.symm,
    s.other_cubic o he hx (o.not_core ha.dy hne hy) (by simp),
    s.other_cubic o hf (by simp) hn.symm (by simp),
    s.other_cubic o hf (by simp) hn.symm (by simp)⟩⟩

structure Gap (H : sys) (x y z : ℝ) where
  s : Frame H
  L : Wing H x y
  R : Wing H z y
  ne : x ≠ z
  far : ¬ (adjGraph H).Adj x z

theorem Wing.classify (j : Wing H x y) (s : Frame H) (he : e ∈ H) (hx : x ∈ e) :
    e = {x,j.a,j.h} ∨ e = {x,y,j.p} ∨ e = {x,j.u,j.v} :=
  eq_of_three_of_deg (s.sd x) j.outside.edge j.near j.far (by simp) (by simp) (by simp)
    (j.outside.not_core j.arc.dy j.arc.ne (by simp))
    (j.outside.not_core j.du (triple_ne s.L j.far).1 (by simp)) j.diff he hx

theorem Wing.disj (j : Wing H x y) (s : Frame H)
    (h : t = j.u ∨ t = j.v) (h' : t = y ∨ t = j.p) : False := by
  have ht : t ∈ ({x,j.u,j.v} : link) := by simp [h]
  have ht' : t ∈ ({x,y,j.p} : link) := by simp [h']
  have hxt : x ≠ t := by
    obtain ⟨h1,h2,_⟩ := triple_ne s.L j.far
    rcases h with hh|hh <;> rw [hh] <;> assumption
  exact j.diff (eq_of_two_common s.L j.near j.far hxt (by simp) ht' (by simp) ht)

namespace Gap
variable (j : Gap H x y z)

def rev (j : Gap H x y z) : Gap H z y x :=
  ⟨j.s,j.R,j.L,j.ne.symm,fun h => j.far h.symm⟩

theorem mid (j : Gap H x y z) : Outer H y j.L.a j.R.a :=
  j.s.outer_of_arcs j.L.arc.rev j.R.arc.rev j.ne

theorem omitZ (j : Gap H x y z) (he : e ∈ H) (hx : x ∈ e) : z ∉ e :=
  fun hz => j.far (inc he hx hz j.ne)

theorem middle (j : Gap H x y z) (he : e ∈ H) (hy : y ∈ e) :
    e = {y,j.L.a,j.R.a} ∨ e = {x,y,j.L.p} ∨ e = {z,y,j.R.p} := by
  have ne : ({x,y,j.L.p} : link) ≠ {z,y,j.R.p} := by
    intro h
    exact j.omitZ j.L.near (by simp) (by rw [h]; simp)
  exact eq_of_three_of_deg (j.s.sd y) j.mid.edge j.L.near j.R.near (by simp) (by simp)
    (by simp) (j.mid.not_core j.L.arc.dx j.L.arc.ne.symm (by simp))
    (j.mid.not_core j.R.arc.dx j.R.arc.ne.symm (by simp)) ne he hy

theorem pq (j : Gap H x y z) : j.L.p ≠ j.R.p := by
  intro h
  have hy := (triple_ne j.s.L j.L.near).2.2
  have he := eq_of_two_common j.s.L j.L.near j.R.near hy (by simp) (by simp)
    (by simp) (by rw [h]; simp)
  exact j.omitZ j.L.near (by simp) (by rw [he]; simp)

theorem outerDisj (j : Gap H x y z) :
    Disjoint ({x,j.L.a,j.L.h} : link) {z,j.R.a,j.R.h} :=
  j.s.apart j.L.arc.rev j.R.arc.rev (triple_ne j.s.L j.mid.edge).2.2
    j.L.outside j.R.outside

end Gap


#print axioms Gap.outerDisj
end PA757.Review.Psi.Rings

