import TwoBorder
/- The two unavailable contacts on the expensive side are separated.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem FiveSides.off (h : FiveSides H A B b z e f) (cross : Spans A B f) : z ∉ e := by
  intro hz
  obtain ⟨y,hy,yb⟩ := cross.has.2
  exact (h.av _ h.sides.ha _ h.za).not_incomp_self (h.onA hz hy yb)

theorem cold_no_iso (a : Allowed H) (s : Sufficient H b) (he : Prior M) (m : H.card ≤ M)
    (v : cost H b ≤ 454) (hx : x ∈ verts H) (bx : 0 < b x) (cold : ¬ Available H x) :
    (isolates H {x}).card = 0 := by
  have sp := del_strict hx
  have := he.nonneg (a.mono sp.1) (s.remark sp.1) ((Finset.card_lt_card sp).trans_le m)
  have := one_le_deg hx
  have cost' := cost_bad a.inA hx cold b
  dsimp only at cost'
  omega

theorem Polar.nonadj (h : Polar H A B x y M) : ¬ Share B x y := by
  rintro ⟨g,gh,xg,yg⟩
  have hx := mem_verts_of_mem gh xg
  have hy := mem_verts_of_mem gh yg
  have c := h.edge.base
  have a := h.edge.rev.a
  have s := h.edge.rev.s
  have ne := h.ne
  have px : 0 < pins {x,y} x := pins_pos.mpr (by simp)
  have py : 0 < pins {x,y} y := pins_pos.mpr (by simp)
  have m := h.edge.rev.lt
  have price : cost B (pins {x,y}) ≤ 406 := by
    have := c.v
    have := h.bill
    have := h.left.min
    omega
  have iso := cold_no_iso a s c.prior m.le (by omega) hx px h.coldx
  have iso' := cold_no_iso a s c.prior m.le (by omega) hy py h.coldy
  have dx : deg B x = 2 := by
    have := h.edge.rev.lm _ hx px
    have := one_le_deg hx
    by_contra d
    have := Finset.card_pos.mpr (show (isolates B {y}).Nonempty from
      ⟨x,leaf_isolated (by omega) gh xg yg ne⟩)
    omega
  let R := del B {x}
  let b := remark B R (pins {x,y})
  have size : B.card = R.card + 2 := by rw [card_eq_card_del_add_deg B x,dx]
  have cost' : cost R b ≤ 111 := by
    have g := cost_bad a.inA hx h.coldx (pins {x,y})
    dsimp only at g
    dsimp only [b,R]
    omega
  have used := weight_del_exact a.inA hx (pins {x,y}) iso
  rw [h.edge.rev.w,Finset.card_pair ne,dx,show pins {x,y} x = 1 by simp [pins]] at used
  have yr : y ∈ verts R := survives_delete hy ne iso
  have pxy : ∀ t ∈ ({y}:link), 0 < pins {x,y} t := by simp
  have sub := del_subset B {x}
  have u := link_extra_marks B (Finset.singleton_subset_iff.mpr yr) pxy
  have t : tau R = tau B := tau_del_of_forced a.inA.edges_nonempty
    (fun U hu hx => h.coldx ⟨U,hu,hx⟩)
  have bad := no_lift_unavailable (O:={y}) t (by simpa using h.coldy)
  obtain ⟨P,Q,eq,hp,hq,dis⟩ := degree_two_links a.inA hx dx iso
  change linkDemands B R = _ at eq
  have neq : P ≠ Q := by intro heq;subst P;simp at dis;simp [dis] at hq
  rw [eq] at u bad
  have r : FiveReq R b y P Q := by
    refine ⟨a.mono sub,s.remark sub,h.edge.rev.lm.remarkable a sub,?_,hp,hq,neq,u,?_,bad⟩
    · change weight R b + 1 = _ at used;omega
    rw [FiveList,← eq]
    intro e he h2 p h1 q h3
    rcases Finset.mem_insert.mp he with rfl|he
    · simp at h2
    exact linkDemands_nonadj a.inA sub he h1 h3
  obtain ⟨D,F,k,p,q,-⟩ := r.low c.prior c.light (by omega) (by omega) (by omega)
  have hg : g ∩ verts R ∈ linkDemands B R := linkDemands_mem.mpr
    ⟨g,Cross.mem_removed gh xg,rfl⟩
  have yg' : y ∈ g ∩ verts R := Finset.mem_inter.mpr ⟨yg,yr⟩
  rw [eq] at hg
  rcases Finset.mem_insert.mp hg with ep|eq'
  · exact k.off q (ep ▸ yg')
  exact k.swap.off p (Finset.mem_singleton.mp eq' ▸ yg')

#print axioms Polar.nonadj
end PA757.Review.Psi
