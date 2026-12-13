import HallCost
/- Two-demand failures and the first two ranges of Local §2.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F D W C : sys} {b : ℝ → ℕ} {e f : link} {x y : ℝ} {M j : ℕ}

structure Failure (F : sys) (b : ℝ → ℕ) (W : sys) : Prop where
  pcs : Pieces F b
  low : LowMarks F b
  used : UsesMarks F b W
  pairs : PairList W
  free : FreePairs F W
  small : ∀ e ∈ W, ∀ C ∈ comps F, e ⊆ verts C → e.card ≤ 2
  short : Short F W (capacity b)
  bad : ¬ Works F W
  two : 2 ≤ W.card
  one : 1 ≤ (touched F W).card

theorem split_failure (a : Allowed H) (sp : Splits H b F) (p : Pieces F (remark H F b))
    (lm : LowMarks H b) (m : UsesMarks H b D) (pl : PairList D) (fp : FreePairs H D)
    (sm : ∀ e ∈ D, e.card ≤ 2) (bad : ¬ CanMeet H D) :
    ∃ W ⊆ D ∪ (H \ F), Failure F (remark H F b) W := by
  have um := m.add_joins sp
  have tri : ∀ e ∈ H \ F, e.card = 3 := fun e he => a.inA.1.card3 _ (Finset.mem_sdiff.mp he).1
  have hl := pl.add_triples tri
  obtain ⟨W,hw,sh,bw,tw,on,_⟩ := p.failure um hl.ne (fun h => bad (sp.meet_of_meet_joins h))
  refine ⟨W,hw,p,lm.split a sp,um.mono hw,hl.mono hw,fun _ he => fp.add_triples sp.sub tri _ (hw he),
    ?_,sh,bw,tw,on⟩
  intro e he C hc sub
  exact sm _ ((Finset.mem_union.mp (hw he)).resolve_right (fun hj => sp.crosses e hj C hc sub))

namespace Failure
variable (r : Failure F b W)
include r

theorem paid : size W ≤ marks F W b := r.used.size_le

theorem many : 2 * W.card ≤ size W + 1 := r.pairs.size_lower

theorem price :
    45*((marks F W b : ℤ)-2*W.card+2)+25*((W.card : ℤ)-1) ≤ cost F b :=
  (r.pcs.short_cost r.short).2

theorem lt : (touched F W).card < W.card := (cap_total F W b).trans_lt r.short

theorem one_piece (h : W.card = 2) :
    ∃ C ∈ comps F, touched F W = {C} ∧ capacity b C = 1 ∧ marks F W b = weight C b ∧
      ∃ z p q, Fork C z p q := by
  have := r.lt
  have := r.one
  obtain ⟨C,ht⟩ := Finset.card_eq_one.mp (show (touched F W).card = 1 by omega)
  have hc := touch_sub (show C ∈ touched F W by simp [ht])
  have hv := verts_subset_meetingFamily r.used.onVerts
  change verts W ⊆ (touched F W).biUnion verts at hv
  rw [ht,Finset.singleton_biUnion] at hv
  have hh : ∀ e ∈ W, C ∈ meetingPieces F e := by
    intro e he
    obtain ⟨x,hx⟩ := r.pairs.ne e he
    exact mem_meetingPieces.mpr ⟨hc,x,Finset.mem_inter.mpr ⟨hx,hv (mem_verts_of_mem he hx)⟩⟩
  have bad : ¬ CanMeet C W := fun hm => r.bad (Works.single r.pcs.a.inA hh hm)
  have hs := r.short
  rw [Short,ht,Finset.sum_singleton] at hs
  have := cap_range b C
  refine ⟨C,hc,ht,by omega,by simp [marks,ht],?_⟩
  have low : ∀ z ∈ verts W, deg C z ≤ 2 := by
    intro z hz
    rw [component_deg hc (hv hz)]
    exact r.low _ (r.used.onVerts hz) (mark_of r.used hz)
  have ex : ∃ e f : link, W = {e,f} ∧ f.card = 2 := by
    obtain ⟨e,f,hne,eq⟩ := Finset.card_eq_two.mp h
    have he : e ∈ W := by simp [eq]
    have hf : f ∈ W := by simp [eq]
    have := r.small _ he C hc ((edge_subset_verts he).trans hv)
    have := r.small _ hf C hc ((edge_subset_verts hf).trans hv)
    have := (r.pairs.ne _ he).card_pos
    have := (r.pairs.ne _ hf).card_pos
    have hu : ¬ (e.card = 1 ∧ f.card = 1) := fun h => hne (r.pairs.unique _ he _ hf h.1 h.2)
    by_cases h2 : f.card = 2
    · exact ⟨e,f,eq,h2⟩
    exact ⟨f,e,eq.trans (Finset.pair_comm _ _),by omega⟩
  obtain ⟨e,f,eq,hf2⟩ := ex
  obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp hf2
  have he : e ∈ W := by simp [eq]
  have hf : ({p,q} : link) ∈ W := by simp [eq]
  obtain ⟨z,hz⟩ := r.pairs.ne _ he
  have hz' := mem_verts_of_mem he hz
  have hp : p ∈ ({p,q} : link) := by simp
  have hq : q ∈ ({p,q} : link) := by simp
  have hp' := mem_verts_of_mem hf hp
  have hq' := mem_verts_of_mem hf hq
  have ip : Incomp C z p := by
    by_contra u
    rw [eq] at bad
    exact bad (pair_meet hz hp u)
  have iq : Incomp C z q := by
    by_contra u
    rw [eq] at bad
    exact bad (pair_meet hz hq u)
  have av := r.pcs.av _ hc _ (hv hz')
  refine ⟨z,p,q,hv hz',hv hp',hv hq',low _ hz',low _ hp',low _ hq',
    av.ne_of_incomp ip,av.ne_of_incomp iq,hpq,?_,ip,iq⟩
  intro ha
  obtain ⟨hn,g,hg,hpg,hqg⟩ := adj_iff_incident.mp ha
  exact r.free _ hf hf2 _ hp _ hq (adj_iff_incident.mpr
    ⟨hn,g,(isClosedIn_of_mem_comps hc).1 hg,hpg,hqg⟩)

theorem expensive (he : Prior M) (margin : ∀ C ∈ comps F, C.card + 2 < M) (two : W.card = 2) :
    59 + 45*((marks F W b : ℤ)-2) ≤ cost F b := by
  obtain ⟨C,hc,_,_,hw,z,p,q,f⟩ := r.one_piece two
  have hv : 59 ≤ val C := by
    by_contra! h
    exact he.simple (r.pcs.a.component hc) (r.pcs.free _ hc) (margin _ hc) (by omega) f
  have h := r.pcs.budget hc
  rw [cost_eq] at h
  omega

theorem dear (l : Light M j) (m : ∀ C ∈ comps F, C.card + 2 ≤ M)
    (n : ∀ C ∈ comps F, C.card + 2 < j) (two : W.card = 2) :
    84 + 45*((marks F W b : ℤ)-2) ≤ cost F b := by
  obtain ⟨C,hc,_,_,hw,z,p,q,f⟩ := r.one_piece two
  have hv : 84 ≤ val C := by
    by_contra! h
    exact l.simple (r.pcs.a.component hc) (r.pcs.free _ hc) (m _ hc) (n _ hc) (by omega) f
  have h := r.pcs.budget hc
  rw [cost_eq] at h
  omega

theorem first (he : Prior M) (margin : ∀ C ∈ comps F, C.card + 2 < M) :
    95 ≤ cost F b ∧ (2 * W.card ≤ size W → 140 ≤ cost F b) := by
  have := r.paid
  have := r.many
  have := r.price
  have := r.two
  have := r.expensive he margin
  omega

end Failure

theorem Light.serve (l : Light M j) (he : Prior M) (a : Allowed H) (s : Sufficient H b)
    (lm : LowMarks H b) (m : UsesMarks H b D) (pl : PairList D) (fp : FreePairs H D)
    (sm : ∀ e ∈ D, e.card ≤ 2) (hm : H.card + 2 < M) (hn : H.card < j)
    (hc : cost H b ≤ 94 ∨ (cost H b ≤ 139 ∧ ∀ e ∈ D, 2 ≤ e.card)) : CanMeet H D := by
  obtain ⟨F,sp⟩ := he.splits a s (by omega) (by rcases hc with h|⟨h,_⟩ <;> omega)
  have p := split_pieces he l a sp (by omega) (fun _ => by omega) hn
    (by rcases hc with h|⟨h,_⟩ <;> omega)
  by_contra bad
  obtain ⟨W,sub,r⟩ := split_failure a sp p lm m pl fp sm bad
  have ⟨h1,h2⟩ := r.first he (by intro C h; have := sp.component_card_le h; omega)
  have := cost_split a.inA sp
  rcases hc with h|⟨h,h3⟩
  · omega
  have hh : ∀ e ∈ W, 2 ≤ e.card := by
    intro e he
    rcases Finset.mem_union.mp (sub he) with h|h
    · exact h3 _ h
    · rw [a.inA.1.card3 _ (Finset.mem_sdiff.mp h).1]
      decide
  have := h2 (pair_size_lower hh)
  omega

#print axioms Light.serve
end PA757.Review.Psi
