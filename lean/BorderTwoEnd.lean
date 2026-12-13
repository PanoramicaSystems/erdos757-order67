import Attach
/- The same restriction of eligible points covers both orders 17 and 29.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

def Tiny (H : sys) := Vector H 10 7 4 ∨ Vector H 22 17 9

theorem LowRow.index (r : LowRow H) (notone : H.card ≠ 1) :
    ∃ a q : ℤ, 1 ≤ a ∧ 0 ≤ q ∧ Lshape H a q ∧
      (q = 0 ∨ 3 ≤ a) ∧ (a ≤ 2 → Tiny H) ∧ (val H ≤ 33 → a = 1) := by
  obtain ⟨a,q,ha,hq,shape⟩ := r.param notone
  refine ⟨a,q,ha,hq,shape,?_,?_,?_⟩
  · unfold Lshape at shape
    rcases r with ⟨⟨n,m,_⟩,_⟩|⟨⟨n,m,_⟩,_⟩|⟨⟨n,m,_⟩,_⟩|⟨⟨n,m,_⟩,_⟩|⟨⟨n,m,_⟩,_⟩|
      ⟨⟨n,m,_⟩,_⟩|⟨⟨n,m,_⟩,_⟩|⟨⟨n,m,_⟩,_⟩ <;> omega
  · intro low
    unfold Lshape at shape
    rcases r with ⟨⟨n,m,_⟩,_⟩|h|h|⟨⟨n,m,_⟩,_⟩|⟨⟨n,m,_⟩,_⟩|
      ⟨⟨n,m,_⟩,_⟩|⟨⟨n,m,_⟩,_⟩|⟨⟨n,m,_⟩,_⟩
    · omega
    · exact .inl h.1
    · exact .inr h.1
    all_goals omega
  intro v
  have := (r.ten v).1.verts
  unfold Lshape at shape
  omega

namespace Polar
variable (h : Polar H A B x y M)
include h

theorem pick : ∃ z, z ∉ verts B ∧ (Share A x y → ({x,y,z}:link) ∈ A) := by
  by_cases share : Share A x y
  · obtain ⟨e,he,xe,ye⟩ := share
    obtain ⟨z,xz,yz,eq⟩ := exists_third h.left.a.inA.1 he xe ye h.ne
    refine ⟨z,?_,fun _ => eq ▸ he⟩
    intro zb
    have za := mem_verts_of_mem he (show z ∈ e by rw [eq];simp)
    have hmem : z ∈ ({x,y}:link) := h.edge.hit ▸ Finset.mem_inter.mpr ⟨za,zb⟩
    simp [Ne.symm xz,Ne.symm yz] at hmem
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset (verts B)
  exact ⟨z,hz,fun hh => (share hh).elim⟩

theorem zero (g : Attach B T x y z) (use : Share A x y → ({x,y,z}:link) ∈ A)
    (ta : Tiny A) (tt : Tiny T) : J H = 0 := by
  have i := h.edge.base.i
  have hx := h.edge.vertices (show x ∈ ({x,y}:link) by simp)
  have hy := h.edge.vertices (show y ∈ ({x,y}:link) by simp)
  have ta : Focused A := ta.imp_right fun t =>
    ⟨t,.inr h.left.pair,h.edge.base.prior.below h.edge.lt.le⟩
  have tt : Focused T := tt.imp_right fun t =>
    ⟨t,.inl ⟨z,g.leaf⟩,h.edge.base.prior.below (by
      have := h.edge.three (Finset.card_pair h.ne)
      have := h.edge.m
      have := h.edge.base.m
      have := g.m
      omega)⟩
  have e := use (i.close _ h.left.a h.left.c ta _ hx _ hy
    (h.edge.low (by simp)) (h.edge.low (by simp)) h.ip)
  have sub : T ⊆ H := by rw [g.eq];exact Finset.insert_subset_iff.mpr ⟨h.edge.sub e,h.edge.rev.sub⟩
  apply J_zero
  intro u hu
  by_cases ub : u ∈ verts B
  · have uv := verts_mono (show B ⊆ T by rw [g.eq];exact Finset.subset_insert _ _) ub
    have eq := (i.leaves _ g.a g.c tt).2 _ g.leaf u (hu.restrict sub uv)
    exact g.fresh (eq ▸ ub)
  have hv := hu.mem
  rw [← h.edge.eq,verts_union] at hv
  have ua := (Finset.mem_union.mp hv).resolve_right ub
  have du := (i.leaves _ h.left.a h.left.c ta).1 u (hu.restrict h.edge.sub ua)
  have hi := h.edge.leaf_contact du
  rw [← h.edge.hit] at hi
  exact ub (Finset.mem_inter.mp hi).2

theorem close : False := by
  have c := h.edge.base
  have he := c.prior
  have i := c.i
  have ne := h.ne
  have m := h.edge.m
  have mb := c.m
  have v := c.v
  have ma := h.edge.three (Finset.card_pair ne)
  have mb' := h.edge.rev.three (Finset.card_pair ne)
  obtain ⟨z,hz,pick⟩ := h.pick
  have g := h.grow hz
  have p := h.left.min
  have bill := h.bill
  have price := g.bill
  have mt := g.m
  have ra := he.table i h.left.a h.left.c h.edge.lt.le h.cap (.inr h.left.pair)
  have rt := he.table i g.a g.c (by omega) (by omega) (.inl ⟨z,g.leaf⟩)
  obtain ⟨a,q,la,lq,sa,qa,ta,na⟩ := ra.index (by omega)
  obtain ⟨d,r,ld,lr,st,rd,tt,nt⟩ := rt.index (by omega)
  have minT : 25 ≤ val (insert {x,y,z} B) := by
    by_contra! no
    exact (c.light _ g.a g.c (by omega) (by omega) (by omega)).1 z g.leaf
  have t0 := h.edge.t
  have cost0 := h.edge.bill
  have := h.edge.nonneg
  have := h.edge.rev.nonneg
  rw [Finset.card_pair ne] at cost0
  have tn := h.edge.n
  rw [Finset.card_pair ne] at tn
  have := g.n
  have := g.t
  unfold Lshape at sa st
  have pos : 0 ≤ val H := by
    by_contra! neg
    have a1 := na (by omega)
    have d1 := nt (by omega)
    have hh := h.zero g pick (ta (by omega)) (tt (by omega))
    rw [val_eq,hh] at neg
    omega
  apply c.fail
  refine ⟨pos,.inr ⟨a+d,q+r,by omega,by omega,by unfold Num.shape;omega⟩,?_,?_,?_,fun ve => by have := ve.verts;omega⟩
  · rintro ⟨n',m',t'⟩
    exact h.zero g pick (ta (by omega)) (tt (by omega))
  · rintro ⟨n',m',t'⟩
    omega
  rintro ⟨n',m',t'⟩
  refine ⟨A,B,x,y,z,h.edge.eq,h.left.a,h.left.c,
    ⟨by omega,by omega,by omega⟩,h.edge.vertices (by simp),h.edge.vertices (by simp),
    h.edge.low (by simp),h.edge.low (by simp),h.ip,g.fresh,g.a,g.c,
    ⟨⟨by omega,by omega,by omega⟩,z,g.leaf⟩,g.leaf⟩

end Polar

theorem Challenge.linked (h : Challenge H M) : Linked H 3 := by
  refine ⟨h.c.connected.1,?_⟩
  intro A B ha hb hd eq
  have t : Border H A B (verts A ∩ verts B) M := ⟨h,ha,hb,hd,eq,rfl⟩
  have := t.two
  by_contra! n
  obtain ⟨D,F,x,y,p⟩ := t.choose_polar (by omega)
  exact p.close

#print axioms Challenge.linked
end PA757.Review.Psi
