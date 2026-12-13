import IslandPath
/- Closing the incompatible triangle case by reduction or a forbidden five-edge configuration.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

variable {v w i j k : ℝ}

namespace Island
variable (r : Island H A M u v w)
include r

theorem opposite (no : ¬ ∃ T, Moved A T) (sep : ¬ Share A v w) : deg A u = 1 := by
  have := one_le_deg r.hu
  have := r.du
  by_contra d
  exact no (r.move (by omega) sep)

theorem no_mix (many : A.card ≠ 1) (no : ¬ ∃ T, Moved A T) (sep : ¬ Share A v w) :
    ¬ Share A u v := by
  rintro ⟨e,he,ue,ve⟩
  have du := r.opposite no sep
  have dv := r.front.opposite no (by
    rintro ⟨f,hf,uf,wf⟩
    have eq := leaf_only du he ue hf uf
    exact sep ⟨e,he,ve,eq ▸ wf⟩)
  apply many
  rw [r.c.double_leaf r.a.inA he ue ve r.ne.1 du dv,Finset.card_singleton]

theorem share (no : ¬ ∃ T, Moved A T) : Share A v w := by
  by_cases h : A.card = 1
  · exact ⟨_,r.single h,by simp,by simp⟩
  by_contra sep
  have uv := r.no_mix h no sep
  have uw := r.back.no_mix h no (fun k => sep k.symm)
  exact r.leaves h (r.opposite no sep) (r.front.opposite no uw) (r.back.front.opposite no uv)

theorem choice : ({u,v,w}:link) ∈ A ∨ ∃ T, Moved A T := by
  by_cases h : ∃ T, Moved A T
  · exact .inr h
  exact .inl (r.adj (r.back.front.share h) (r.front.share h) (r.share h))

theorem first_done (vA : val A ≤ 98) : A.card = 1 := by
  have m := r.small
  rcases r.choice with edge|⟨T,p⟩
  · exact r.base.light.edge_triple r.base.prior r.a r.c (by omega) (by omega)
      (by omega) edge r.du r.dv r.uv r.uw r.vw
  have := p.v
  have := p.m
  have := r.base.prior _ p.a p.c (by omega)
  omega
end Island

namespace TwoView
variable (r : TwoView H K F D A B M x b)
include r

theorem spoke_edge (he : e ∈ D) : insert x e ∈ H := by
  apply r.restore
  rw [r.demands,r.equal] at he
  simpa using he

theorem distinct (he : e ∈ D) (hf : f ∈ D) (ne : e ≠ f) : insert x e ≠ insert x f := by
  have xe : x ∉ e := fun h => r.nox (r.point he h)
  have xf : x ∉ f := fun h => r.nox (r.point hf h)
  intro eq
  exact ne (by simpa [xe,xf] using congrArg (fun g : link => g.erase x) eq)

theorem finish (ca : val A ≤ 98) (a : Island H A M u v w) (b' : Island H B M i j k)
    (hs : Star3 H x u i v j w k) : False := by
  have one := a.first_done ca
  have e := r.subA (a.single one)
  rcases b'.choice with f|⟨T,p⟩
  · exact not_both_triples r.base.a.inA hs e (r.swap.subA f)
  obtain ⟨⟨na,ma,ta⟩,va⟩ := r.lone one
  have := r.bill
  have := r.no_join
  have := r.order
  have := r.edges
  have := r.cover
  have := p.v
  exact r.base.down (T:=T) ⟨p.a,p.c,by rw [p.n];omega,by have := p.m;omega,
    by rw [p.t];omega,by omega⟩ (by
      intro vec s _
      obtain ⟨y,dy⟩ := p.leaf
      have := r.base.m
      have := vec.edges
      have := s.v.edges
      have v : val T ≤ 0 := by
        rw [val_eq,s.v.verts,s.v.edges,s.v.cover]
        omega
      exact (r.base.light T s.a s.c (by omega) (by omega) (by omega)).1 _ dy)

theorem choose_finish (ca : val A ≤ 98) : False := by
  obtain ⟨e,f,g,ef,eg,fg,eq⟩ := Finset.card_eq_three.mp r.three
  have o : PortOrder D e f g :=
    ⟨by rw [eq];simp,by rw [eq];simp,by rw [eq];simp,ef,eg,fg⟩
  obtain ⟨u,ua,i,ib,rfl⟩ := r.crossing o.he
  obtain ⟨v,va,j,jb,rfl⟩ := r.crossing o.hf
  obtain ⟨w,wa,k,kb,rfl⟩ := r.crossing o.hg
  exact r.finish ca (r.obtain_island o (by simp) (by simp) (by simp) ua va wa)
    (r.swap.obtain_island o (by simp) (by simp) (by simp) ib jb kb)
    (star3_of_edges r.dx (r.spoke_edge o.he) (r.spoke_edge o.hf) (r.spoke_edge o.hg)
      (r.distinct o.he o.hf ef) (r.distinct o.he o.hg eg) (r.distinct o.hf o.hg fg))

theorem impossible : False := by
  by_cases first : val A ≤ 98
  · exact r.choose_finish first
  have := r.bill
  have := r.base.v
  exact r.swap.choose_finish (by omega)
end TwoView

theorem Challenge.cubic_delete (h : Challenge H M) (dx : deg H x = 3) :
    CutFree (del H {x}) ∧ val (del H {x}) ≤ 107 := by
  obtain ⟨K,F,D,b,r⟩ := h.view dx
  have := r.pos
  have := r.count2
  by_cases one : (comps F).card = 1
  · rw [← r.eq]
    exact r.one_done one
  obtain ⟨A,B,ne,eq⟩ := Finset.card_eq_two.mp (show (comps F).card = 2 by omega)
  exact (TwoView.impossible (H:=H) (K:=K) (F:=F) (D:=D) (A:=A) (B:=B) (M:=M)
    (x:=x) (b:=b) ⟨r,r.pcs.a.inA,eq,ne⟩).elim

#print axioms Challenge.cubic_delete
end PA757.Review.Psi
