import Trim
/- The support-deletion state, and its two-row resolution.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R H F A B L : sys} {u v w i a j b x y p q : ℝ} {M N : ℕ}
  {e f g I X : link} {d : ℝ → ℕ}

structure Vector (K : sys) (n m t : ℕ) : Prop where
  verts : (E757.verts K).card = n
  edges : K.card = m
  cover : tau K = t

def Atom (K : sys) := Vector K 10 7 4 ∧ ∃ x, deg K x = 1

structure Binary (K A B : sys) : Prop where
  a : Allowed A
  b : Allowed B
  ca : CutFree A
  cb : CutFree B
  ya : HasPair A
  yb : HasPair B
  va : 25 ≤ val A
  vb : 25 ≤ val B
  price : val A + val B ≤ val K + 20
  nv : (verts K).card = (verts A).card + (verts B).card + 2
  nm : K.card = A.card + B.card + 3
  nt : tau K = tau A + tau B + 1
  nj : J K ≤ J A + J B + 1

structure Shed (K R : sys) (e I : link) (d : ℝ → ℕ) : Prop extends ColdSet R d I where
  ka : Allowed K
  kc : CutFree K
  marked : d = remark K R 0
  edge : e ∈ K
  small : R ⊆ K
  gone : verts K \ verts R = e
  bill : cost R d ≤ val K + 515
  size : K.card = R.card + 3
  drop : tau K = tau R + 2
  loss : J K ≤ J R + 1
  three : 3 ≤ I.card
  four : I.card ≤ 4
  count : ∀ x ∈ I, 0 < d x ∧ deg R x + d x ≤ 3
  near : ∀ x ∈ I, ∃ y ∈ e, Share K x y

theorem Light.shed (l : Light M N) (he : Prior M) (ha : Allowed K) (hc : CutFree K)
    (hm : K.card ≤ M) (hn : K.card ≤ N) (hu : val K ≤ 107)
    (h : CornerCut K R e f g) (u0 : u ∈ e) (du : deg K u = 1) :
    Shed K R e (anchors R (remark K R 0)) (remark K R 0) := by
  obtain ⟨gone,size,c,w,loss,bill⟩ := l.trim he ha hc hm hn hu h u0 du
  have s := hc.remark h.sub
  have sb := h.sub.1
  have lm := (low_zero K).remarkable ha sb
  refine ⟨⟨ha.mono sb,c,s,w,anchors_vertices,?_,?_,h.bad⟩,ha,hc,rfl,h.edges.1,sb,gone,bill,
    size,h.drop,loss,?_,?_,?_,?_⟩
  · intro x hx
    exact mem_anchors.mpr ⟨by by_contra hn; have := s.1 x hn; omega,hx⟩
  · intro x hx
    obtain ⟨hv,pos⟩ := mem_anchors.mp hx
    exact lm _ hv pos
  · have := h.contacts ha.inA
    simpa [gone] using this
  · exact (anchors_card_le R (remark K R 0)).trans w.le
  · intro x hx
    obtain ⟨hv,pos⟩ := mem_anchors.mp hx
    refine ⟨pos,?_⟩
    rw [remark_apply hv,Pi.zero_apply,zero_add,← deg_split sb]
    exact ha.subcubic x
  intro x hx
  obtain ⟨hv,pos⟩ := mem_anchors.mp hx
  rw [remark_apply hv,Pi.zero_apply,zero_add] at pos
  obtain ⟨t,ht,hx⟩ := in_verts_iff.mp (mem_verts_of_deg_pos pos)
  have ht' := (Finset.mem_sdiff.mp ht).1
  rw [h.lost] at ht
  have hit : (e ∩ t).Nonempty := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact ⟨u,Finset.mem_inter.mpr ⟨u0,u0⟩⟩
    · exact h.incidentL
    · exact h.incidentR
  obtain ⟨y,hy⟩ := hit
  obtain ⟨ye,yt⟩ := Finset.mem_inter.mp hy
  exact ⟨y,ye,t,ht',hx,yt⟩

theorem Light.support (l : Light M N) (he : Prior M) (a : Allowed K) (c : CutFree K)
    (m : K.card ≤ M) (n : K.card ≤ N) (h : val K ≤ 107)
    (edge : ({u,v,w}:link) ∈ K) (du : deg K u = 1) (dv : deg K v = 2) (dw : deg K w = 2) :
    ∃ R I d, Shed K R {u,v,w} I d := by
  obtain ⟨i,a',j,b,t⟩ := trim_cut he a c m h edge du dv dw
  exact ⟨_,_,_,l.shed he a c m n h t (by simp) du⟩

namespace Shed
variable (s : Shed K R e I d)
include s

theorem vertices : (verts K).card = (verts R).card + 3 := by
  have h := Finset.card_sdiff_add_card_eq_card (verts_mono s.small)
  rw [s.gone,s.ka.inA.1.card3 _ s.edge] at h
  omega

theorem common (hx : x ∈ I) : Narrow K (insert x e) 1 := by
  obtain ⟨z,hz,sh⟩ := s.near _ hx
  have hit : ∀ y ∈ insert x e, Share K y z := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact sh
    exact ⟨e,s.edge,hy,hz⟩
  exact .one (fun a ha b hb => ⟨z,hit a ha,hit b hb⟩)

theorem sum_marks : ∑ x ∈ I, d x = 4 := by
  have hI : anchors R d = I := by
    ext x
    exact ⟨fun h => s.pos _ (mem_anchors.mp h).2,fun h => mem_anchors.mpr ⟨s.sub h,(s.count _ h).1⟩⟩
  rw [← hI,anchors_weight,s.w]

theorem dup (h : I.card = 3) : ∃ y ∈ I, d y = 2 ∧ deg R y = 1 := by
  have ex : ∃ y ∈ I, 2 ≤ d y := by
    by_contra! hn
    have hh := Finset.sum_le_sum (s:=I) (f:=d) (g:=fun _ => 1) (fun z hz => by have := hn z hz; omega)
    rw [s.sum_marks,Finset.sum_const,h] at hh
    norm_num at hh
  obtain ⟨y,hy,hd⟩ := ex
  have := s.count _ hy
  have := one_le_deg (s.sub hy)
  exact ⟨y,hy,by omega,by omega⟩

theorem resolve (l : Light M N) (he : Prior M) (hm : K.card ≤ M) (hn : K.card ≤ N)
    (h : val K ≤ 52) :
    (∃ A B, Binary K A B) ∨ (I.card = 3 ∧ Marks R I ∧ ¬ F7Free (insert I R)) := by
  have := s.size
  have := s.bill
  by_cases ex : ∃ i ∈ I, ∃ j ∈ I, ∃ p, ({i,j,p}:link) ∈ R
  · left
    obtain ⟨i,hi,j,hj,p,hp⟩ := ex
    obtain ⟨q,L,g⟩ := s.toColdSet.replace hi hj hp
    obtain ⟨D,B,r,cd,cb,yd,yb,vd,vb,price⟩ := g.sides l he (by omega) (by omega) s.three s.four (by omega)
    refine ⟨D,B,g.allowed.component r.hd,g.allowed.component r.hb,cd,cb,yd,yb,vd,vb,by omega,?_,?_,?_,?_⟩
    · have hh : (verts L).card = (verts D).card + (verts B).card := by
        rw [← r.split,verts_union,Finset.card_union_of_disjoint r.disjoint]
      rw [g.verts_eq,Finset.card_insert_of_notMem g.fresh] at hh
      have := s.vertices
      omega
    · have hh : L.card = D.card + B.card := by
        rw [← r.split,Finset.card_union_of_disjoint
          (disjoint_of_comps g.allowed.inA.edges_nonempty r.hd r.hb r.distinct)]
      have := g.card
      omega
    · have := s.drop
      have := r.tau_joint
      omega
    · have := g.no_loss
      have hh := J_union D B
      rw [r.split] at hh
      have := s.loss
      omega
  right
  have sep : Marks R I := by
    refine ⟨s.a.inA.1,s.a.subcubic,s.low,?_⟩
    intro i hi j hj ij hadj
    obtain ⟨_,f,hf,hif,hjf⟩ := adj_iff_incident.mp hadj
    obtain ⟨p,-,-,rfl⟩ := exists_third s.a.inA.1 hf hif hjf ij
    exact ex ⟨i,hi,j,hj,p,hf⟩
  have h3 : I.card = 3 := by
    by_contra ne
    have := s.three
    have := s.four
    exact s.toColdSet.nonsep sep he (by omega) (by omega) (by omega)
  obtain ⟨y,hy,_,dy⟩ := s.dup h3
  exact ⟨h3,sep,s.toColdSet.repeated he (by omega) (by omega) sep h3 hy dy⟩

end Shed
#print axioms Light.shed
#print axioms Shed.resolve
end PA757.Review.Psi
