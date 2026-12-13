import Boundary
/- First consequences of two contacts. Availability and polarisation.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem Border.three (h : Border H A B I M) (ct : I.card = 2) : 3 ≤ A.card := by
  obtain ⟨e,he⟩ := h.na
  have ex : ∃ x ∈ e, x ∉ I := by
    by_contra! sub
    have := Finset.card_le_card (show e ⊆ I from sub)
    have := h.a.inA.1.card3 _ he
    omega
  obtain ⟨x,hx,nx⟩ := ex
  have hv := mem_verts_of_mem he hx
  have hd := h.base.min_deg (verts_mono h.sub hv)
  rw [← h.internal hv nx] at hd
  have ext : ∃ f ∈ A, f ≠ e := by
    by_contra! hs
    have h1 : A ⊆ {e} := fun _ he' => Finset.mem_singleton.mpr (hs _ he')
    have := deg_mono h1 x
    have := deg_le_one_single (Finset.card_singleton e) x
    omega
  obtain ⟨f,hf,ne⟩ := ext
  have inter := h.a.inA.1.linear f hf e he ne
  have sz := Finset.card_union_add_card_inter f e
  have sub := Finset.union_subset (edge_subset_verts hf) (edge_subset_verts he)
  have := Finset.card_le_card sub
  rw [h.a.inA.1.card3 f hf,h.a.inA.1.card3 e he] at sz
  have l : ∀ x ∈ verts A, 2 ≤ deg A x + if x ∈ I then 1 else 0 := by
    intro z hz
    split
    · have := one_le_deg hz;omega
    next nz =>
      rw [h.internal hz nz,add_zero]
      exact h.base.min_deg (verts_mono h.sub hz)
  have sum := Finset.sum_le_sum (s:=verts A) l
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,sum_deg_eq h.a.inA.1,
    Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr h.vertices,ct] at sum
  simp only [Nat.cast_id] at sum
  omega

theorem connected_two (a : InA H) (hn : H.Nonempty) (s : Sufficient H b) (w : weight H b = 2) :
    Connected H := by
  have := s.two_le_weight
  have := one_le_ncomp a.edges_nonempty hn
  exact connected_of_ncomp a (by omega)

structure Polar (H A B : sys) (x y : ℝ) (M : ℕ) : Prop where
  edge : Border H A B {x,y} M
  ne : x ≠ y
  ip : Incomp A x y
  left : RowPair A
  cap : val A ≤ 52
  right : Connected B
  coldx : ¬ Available B x
  coldy : ¬ Available B y
  bill : val A + cost B (pins {x,y}) ≤ val H + 414

theorem Border.polar (h : Border H A B {x,y} M) (ne : x ≠ y) (low : cost A (pins {x,y}) ≤ 249) :
    Polar H A B x y M := by
  have he := h.base.prior
  have l := h.base.light
  have ca := h.a
  have cb := h.rev.a
  have ct := Finset.card_pair ne
  have va := h.nonneg
  have vb := h.rev.nonneg
  have t := h.t
  have v := h.base.v
  have bill := h.bill
  rw [ct] at bill
  have zero : tau H = tau A + tau B := by omega
  have ax := h.vertices (show x ∈ ({x,y}:link) by simp)
  have ay := h.vertices (show y ∈ ({x,y}:link) by simp)
  have bx := h.rev.vertices (show x ∈ ({x,y}:link) by simp)
  have by' := h.rev.vertices (show y ∈ ({x,y}:link) by simp)
  have px : 0 < pins {x,y} x := pins_pos.mpr (by simp)
  have py : 0 < pins {x,y} y := pins_pos.mpr (by simp)
  have coldx := h.cold zero (he.anchor ca h.s h.lt.le low ax px)
  have coldy := h.cold zero (he.anchor ca h.s h.lt.le low ay py)
  have ac := connected_two ca.inA h.na h.s (h.w.trans ct)
  have bc := connected_two cb.inA h.nb h.rev.s (h.rev.w.trans ct)
  have m := h.m
  have mb := h.base.m
  have cta := h.three ct
  have ctb := h.rev.three ct
  have ip : Incomp A x y := by
    by_contra no
    have hold := h.hold zero (prescribe_pair_iff.mpr no)
    have d := cost_pair cb.inA bx by' ne (pins {x,y})
    dsimp only at d
    have hz := del_subset B {x,y}
    have nn := he.nonneg (cb.mono hz) (h.rev.s.remark hz)
      ((Finset.card_le_card hz).trans_lt h.rev.lt)
    have := one_le_deg bx
    have := one_le_deg by'
    omega
  have lower := (l.bad_two he cb h.rev.s h.rev.lm (by omega) (by omega) bx by' ne
    px py coldx coldy).1
  have cf := l.hub he ca ac h.s h.lm h.lt (by omega) (.inl (by omega)) ax px (by
    intro z hz bz nx
    have zy := Finset.mem_singleton.mp ((Finset.mem_insert.mp (pins_pos.mp bz)).resolve_left nx)
    exact zy.symm ▸ ip)
  have pos := l.incomp_cost he ca h.s h.lt (by omega) ax ay px py ip
  have pc := cost_eq A (pins {x,y})
  rw [h.w,ct] at pc
  exact ⟨h,ne,ip,⟨ca,cf,⟨x,ax,y,ay,h.lm _ ax px,h.lm _ ay py,ip⟩,by omega⟩,
    by omega,bc,coldx,coldy,by omega⟩

theorem Border.choose_polar (h : Border H A B I M) (ct : I.card = 2) :
    ∃ D F x y, Polar H D F x y M := by
  obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp ct
  have bill := h.bill
  have := h.base.v
  have := h.t
  rw [ct] at bill
  by_cases low : cost A (pins {x,y}) ≤ 249
  · exact ⟨A,B,x,y,h.polar ne low⟩
  exact ⟨B,A,x,y,h.rev.polar ne (by omega)⟩

#print axioms Border.choose_polar
end PA757.Review.Psi
