import HomeJoin
/- Persistence and its connected-hub consequence, Local §4.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F D W C A B : sys} {b : ℝ → ℕ} {e f X T : link} {x y z p q : ℝ} {M j k : ℕ}

theorem Light.persist (l : Light M j) (he : Prior M) (a : Allowed H) (c : Connected H)
    (sp : Splits H b F) (m : H.card < M) (n : H.card < j) (h : HomeBudget H b)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (bx : 0 < b x) (by' : 0 < b y)
    (dx : deg H x ≤ 2) (dy : deg H y ≤ 2) (ip : Incomp H x y) :
    ∃ C ∈ comps F, x ∈ verts C ∧ y ∈ verts C ∧ Incomp C x y := by
  have g := split_pieces he l a sp m.le (fun _ => m) n (h.le.trans (by decide))
  have u := single_pair_marks hx hy bx by'
  have u' := u.add_joins sp
  by_contra! ok
  have bad : ¬ CanMeet F (singles x y ∪ (H \ F)) := fun hh =>
    singles_bad ip (sp.meet_of_meet_joins hh)
  have ne : ∀ e ∈ singles x y ∪ (H \ F), e.Nonempty := by
    intro e he
    rcases Finset.mem_union.mp he with he|he
    · simp only [singles,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl <;> simp
    exact a.inA.edges_nonempty e (Finset.mem_sdiff.mp he).1
  obtain ⟨W,hw,sh,bw,_⟩ := g.failure u' ne bad
  apply bw
  apply Works.of_meet g.a.inA (u'.mono hw).onVerts
  rcases (W ∩ (H \ F)).eq_empty_or_nonempty with hh|⟨e,he⟩
  · apply weaken (home_both g (sp.verts_eq.symm ▸ hx) (sp.verts_eq.symm ▸ hy) ok)
    exact fun _ h => (Finset.mem_union.mp (hw h)).resolve_right
      (Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hh) h)
  obtain ⟨hw',he⟩ := Finset.mem_inter.mp he
  obtain ⟨h3,h2,int1,v⟩ := home_large a.inA c sp g h u hw sh he hw'
  have sb : W ⊆ insert e (singles x y) := by
    intro f hf
    rcases Finset.mem_union.mp (hw hf) with hs|hj
    · exact Finset.mem_insert_of_mem hs
    have hfe : f = e := Finset.mem_singleton.mp (int1 ▸ (Finset.mem_inter.mpr ⟨hf,hj⟩ :
      f ∈ W ∩ (H \ F)))
    simp [hfe]
  have eq := Finset.eq_of_subset_of_card_le sb (by
    have := Finset.card_insert_le e (singles x y)
    have : (singles x y).card ≤ 2 := by
      simpa [singles] using Finset.card_insert_le ({x}:link) ({{y}}:sys)
    omega)
  rw [eq] at h2 v ⊢
  exact l.home_join a sp g m.le n he hx hy dx dy ok h2 v

theorem Light.transfer (l : Light M j) (he : Prior M) (a : Allowed H) (c : Connected H)
    (sp : Splits H b F) (m : H.card < M) (n : H.card < j) (h : HomeBudget H b)
    (hc : C ∈ comps F) (hx : x ∈ verts C) (hy : y ∈ verts H) (bx : 0 < b x) (by' : 0 < b y)
    (dx : deg H x ≤ 2) (dy : deg H y ≤ 2) (ip : Incomp H x y) :
    y ∈ verts C ∧ Incomp C x y := by
  have hx' := verts_mono ((isClosedIn_of_mem_comps hc).1.trans sp.sub) hx
  obtain ⟨B,hb,xb,yb,ib⟩ := l.persist he a c sp m n h hx' hy bx by' dx dy ip
  have eq := (vertex_comp_unique hb xb).symm.trans (vertex_comp_unique hc hx)
  exact eq ▸ (show y ∈ verts B ∧ Incomp B x y from ⟨yb,ib⟩)

theorem Light.hub (l : Light M j) (he : Prior M) (a : Allowed H) (c : Connected H)
    (s : Sufficient H b) (lm : LowMarks H b) (m : H.card < M) (n : H.card < j)
    (h : HomeBudget H b) (hx : x ∈ verts H) (bx : 0 < b x)
    (ip : ∀ y ∈ verts H, 0 < b y → y ≠ x → Incomp H x y) : CutFree H := by
  by_contra cut
  obtain ⟨F,sp⟩ := he.splits a s m (h.le.trans (by decide))
  have hx' : x ∈ verts F := sp.verts_eq.symm ▸ hx
  have hc : compOf F x ∈ comps F := mem_comps.mpr ⟨x,hx',rfl⟩
  have xv := mem_verts_compOf hx'
  obtain ⟨y,hy,by',hn⟩ := sp.separates cut _ hc
  exact hn (l.transfer he a c sp m n h hc xv hy bx by' (lm _ hx bx) (lm _ hy by')
    (ip _ hy by' (fun h => hn (h.symm ▸ xv)))).1

theorem Light.incomp_cost (l : Light M j) (he : Prior M) (a : Allowed H)
    (s : Sufficient H b) (m : H.card < M) (n : H.card < j)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (bx : 0 < b x) (by' : 0 < b y)
    (ip : Incomp H x y) : 25 ≤ cost H b := by
  by_contra! h
  apply singles_bad ip
  apply l.low_cost he a s m n (by omega) (single_pair_marks hx hy bx by')
  intro e he
  simp only [singles,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl <;> simp

theorem marks_three (hz : z ∈ verts H) (hp : p ∈ verts H) (hq : q ∈ verts H)
    (bz : 0 < b z) (bp : 0 < b p) (bq : 0 < b q)
    (zp : z ≠ p) (zq : z ≠ q) (pq : p ≠ q) : 3 ≤ weight H b := by
  have sub := Finset.insert_subset_iff.mpr ⟨hz,pair_subset hp hq⟩
  have hh := Finset.sum_le_sum_of_subset (f:=b) sub
  rw [Finset.sum_insert (by simp [zp,zq]),Finset.sum_pair pq] at hh
  unfold weight
  omega

theorem weight_piece (_sp : Splits H b F) (hc : C ∈ comps F) :
    weight C (remark H F b) = weight C b + weight C (deg (H \ F)) := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun z hz => remark_apply
    (verts_mono (isClosedIn_of_mem_comps hc).1 hz))

theorem Light.fork_more (l : Light M j) (he : Prior M) (a : Allowed H) (c : Connected H)
    (s : Sufficient H b) (m : H.card + 2 < M) (n : H.card + 2 < j)
    (h : cost H b ≤ 173) (hw : 4 ≤ weight H b)
    (bz : 0 < b z) (bp : 0 < b p) (bq : 0 < b q) (f : Fork H z p q) : False := by
  by_cases cut : CutFree H
  · have := cost_eq H b
    exact l.simple a cut (by omega) n (by omega) f
  obtain ⟨F,sp⟩ := he.splits a s (by omega) (by omega)
  have hh : HomeBudget H b := Or.inr ⟨by omega,by omega⟩
  obtain ⟨C,hc,hz,hp,ip⟩ := l.persist he a c sp (by omega) (by omega) hh
    f.hz f.hp bz bp f.dz f.dp f.ip
  obtain ⟨hq,iq⟩ := l.transfer he a c sp (by omega) (by omega) hh hc hz f.hq bz bq f.dz f.dq f.iq
  have sb := (isClosedIn_of_mem_comps hc).1.trans sp.sub
  have hv : val C ≤ 83 := by
    obtain ⟨e,he',ht⟩ := sp.join_touches c (sp.joins_nonempty a.inA c cut) hc
    have := weight_deg_pos he' ht
    have := marks_three hz hp hq bz bp bq f.zp f.zq f.pq
    have g := split_pieces he l a sp (by omega) (fun _ => by omega) (by omega) (by omega)
    have h0 := (g.budget hc).trans (cost_split a.inA sp)
    rw [cost_eq,weight_piece sp hc] at h0
    omega
  have := sp.component_card_le hc
  refine l.simple (a.mono sb) (sp.free _ hc) (by omega) (by omega) hv
    ⟨hz,hp,hq,(deg_mono sb _).trans f.dz,(deg_mono sb _).trans f.dp,(deg_mono sb _).trans f.dq,
      f.zp,f.zq,f.pq,?_,ip,iq⟩
  intro ha
  obtain ⟨hne,e,he',hpe,hqe⟩ := adj_iff_incident.mp ha
  exact f.nonadj (adj_iff_incident.mpr ⟨hne,e,sb he',hpe,hqe⟩)

#print axioms Light.persist
#print axioms Light.hub
#print axioms Light.fork_more
end PA757.Review.Psi
