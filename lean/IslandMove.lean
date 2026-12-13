import IslandGrow
/- Cut-freeness and the exact index shift after replacing a degree-two contact.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

variable {v w l : ℝ}

structure Moved (A T : sys) : Prop where
  a : Allowed T
  c : CutFree T
  n : (verts T).card = (verts A).card
  m : T.card + 1 = A.card
  t : tau T = tau A
  v : val T ≤ val A - 129
  leaf : ∃ y, deg T y = 1

theorem Island.move (r : Island H A M u v w) (du : deg A u = 2) (sep : ¬ Share A v w) :
    ∃ T, Moved A T := by
  have fk : Fork A u v w :=
    ⟨r.hu,r.hv,r.hw,r.du,r.dv,r.dw,r.ne.1,r.ne.2.1,r.ne.2.2,
      fun h => sep (adj_iff_incident.mp h).2,r.uv,r.uw⟩
  obtain ⟨y,l,g⟩ := fork_result fk r.a r.c.connected
  let L := twoEdge A u v w y l
  let T := del L {u,l}
  let b := remark L T 0
  have s := r.small
  have cheap := r.cheap
  have a : Allowed L := g.allowed
  have c : CutFree L := g.free r.c
  have pr : val L ≤ val A - 59 := g.bound
  have m : L.card = A.card + 2 := g.card
  have t : tau L = tau A + 1 := g.tau_eq
  have n : (verts L).card = (verts A).card + 2 := by
    rw [g.vertices,Finset.card_insert_of_notMem g.fresh',Finset.card_insert_of_notMem g.fresh]
  have h : deg L u = 3 ∧ Connected T ∧ deg T y = 1 := r.grown du g
  have edge : ({y,u,l}:link) ∈ L := Finset.mem_insert_self _ _
  have hu : u ∈ ({y,u,l}:link) := by simp
  have hl : l ∈ ({y,u,l}:link) := by simp
  have vu := mem_verts_of_mem edge hu
  have vl := mem_verts_of_mem edge hl
  have ul := (triple_ne a.inA.1 edge).2.2
  have sh : Share L u l := ⟨_,edge,hu,hl⟩
  have ip : Incomp L u l := (leaf_incomp g.leaf edge hl hu ul.symm).symm
  have d4 : deg L u + deg L l = 4 := by rw [h.1,g.leaf]
  obtain ⟨iso,_,drop,gone,sz,_⟩ :=
    r.base.prior.pair_data a c (by omega) (by omega) vu vl ip d4.ge
  have av := r.base.prior.all_free a c (by omega) (by omega) _ vu
  obtain ⟨z,e,f,req,_⟩ := five_from_links a c vu vl ul sh d4 iso av
  change FiveReq T b z e f at req
  have total : cost T b ≤ val L + 65 := by
    have bound := (Narrow.pair sh).incomp a.inA vu vl ul ip
    unfold b T
    omega
  change T.card + 3 ≤ L.card at sz
  have cf : CutFree T := by
    by_contra bad
    obtain ⟨F,k⟩ := req.split r.base.light r.base.prior (by omega) (by omega)
      (by omega) h.2.1 bad
    have := k.total
    omega
  change tau T + 1 = tau L at drop
  change (verts T).card + 2 = (verts L).card at gone
  have size : T.card + 3 = L.card := by
    have := pair_loss_share a.inA ul sh
    have := Finset.card_sdiff_add_card_eq_card (del_subset L {u,l})
    unfold T
    omega
  rw [cost_eq,req.w] at total
  exact ⟨T,req.a,cf,by omega,by omega,by omega,by omega,_,h.2.2⟩

#print axioms Island.move
end PA757.Review.Psi
