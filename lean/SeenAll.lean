import Persist
/- The 128 bound when demands see all components, and the analogous
   one-pair bound. Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F D W C A B : sys} {b : ℝ → ℕ} {e f X T : link} {x y z p q : ℝ} {M j k : ℕ}

theorem same_seen (sp : Splits H b F) (all : touched F W ⊆ comps H)
    (full : comps H ⊆ touched H W) : touched F W = comps H := by
  apply Finset.Subset.antisymm all
  intro C hc
  obtain ⟨e,he,hit⟩ := touch_iff.mp (full hc)
  obtain ⟨x,hx,hv⟩ := met_point hit
  have xv : x ∈ verts F := sp.verts_eq.symm ▸ verts_mono (isClosedIn_of_mem_comps hc).1 hv
  have xv' := mem_verts_compOf xv
  have hx' := met_from_touch he (meeting_of_mem (mem_comps.mpr ⟨x,xv,rfl⟩) hx xv')
  have eq := (vertex_comp_unique (all hx') xv').symm.trans (vertex_comp_unique hc hv)
  exact eq ▸ hx'

theorem Light.seen128 (l : Light M j) (he : Prior M) (a : Allowed H) (s : Sufficient H b)
    (lm : LowMarks H b) (m : UsesMarks H b D) (pl : PairList D) (fp : FreePairs H D)
    (sm : ∀ e ∈ D, e.card ≤ 2) (hm : H.card + 2 < M) (hn : H.card + 2 < j)
    (hc : comps H ⊆ touched H D) (hw : 6 ≤ weight H b) (hd : D.card ≤ 3)
    (cost0 : cost H b ≤ 128) : CanMeet H D := by
  obtain ⟨F,sp⟩ := he.splits a s (by omega) (by omega)
  have p := split_pieces he l a sp (by omega) (fun _ => by omega) (by omega) (by omega)
  by_contra bad
  obtain ⟨W,sub,r⟩ := split_failure a sp p lm m pl fp sm bad
  have := cost_split a.inA sp
  have := r.two
  have := r.paid
  have := r.many
  have := r.dear l (by intro C h; have := sp.component_card_le h; omega)
    (by intro C h; have := sp.component_card_le h; omega)
  have ⟨h1,h2⟩ := demand_size a.inA r.pairs sub
  have := r.price
  have none := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp (show (W ∩ (H \ F)).card = 0 by omega))
  have sub' := covers_components a.inA sp m sub none (by omega)
  have wD : W ⊆ D := fun _ h => (Finset.mem_union.mp (sub h)).resolve_right
    (Finset.disjoint_left.mp none h)
  have eq := Finset.eq_of_subset_of_card_le wD (by omega)
  have eq' := same_seen sp sub' (eq.symm ▸ hc)
  have := old_marks sp eq' a.inA
  omega

theorem Light.with_pair (l : Light M j) (he : Prior M) (a : Allowed H) (s : Sufficient H b)
    (lm : LowMarks H b) (hm : H.card + 2 < M) (hn : H.card + 2 < j)
    (u : UsesMarks H b {{z},e}) (h2 : e.card = 2)
    (na : ∀ p ∈ e, ∀ q ∈ e, ¬ (adjGraph H).Adj p q)
    (hc : comps H ⊆ meetingPieces H e)
    (cost0 : cost H b ≤ 128 ∨ (cost H b ≤ 173 ∧ 4 ≤ weight H b)) : CanMeet H {{z},e} := by
  have hz' : z ∈ verts ({{z},e}:sys) := mem_verts_of_mem (by simp) (Finset.mem_singleton_self z)
  have hz := u.onVerts hz'
  have h0 : cost H b ≤ 204 := by omega
  have av := he.avail a s (by omega) h0
  by_cases c : Connected H
  · obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp h2
    have hp : p ∈ ({p,q}:link) := by simp
    have hq : q ∈ ({p,q}:link) := by simp
    have hl : ({p,q}:link) ∈ ({{z},{p,q}}:sys) := by simp
    have hp' := mem_verts_of_mem hl hp
    have hq' := mem_verts_of_mem hl hq
    have bz := mark_of u hz'
    have bp := mark_of u hp'
    have bq := mark_of u hq'
    by_contra bad
    have ip : Incomp H z p := by by_contra h; exact bad (pair_meet (Finset.mem_singleton_self z) hp h)
    have iq : Incomp H z q := by by_contra h; exact bad (pair_meet (Finset.mem_singleton_self z) hq h)
    have f : Fork H z p q :=
      ⟨hz,u.onVerts hp',u.onVerts hq',lm _ hz bz,lm _ (u.onVerts hp') bp,lm _ (u.onVerts hq') bq,
       (av z hz).ne_of_incomp ip,(av z hz).ne_of_incomp iq,hpq,na p hp q hq,ip,iq⟩
    rcases cost0 with h|⟨h,w⟩
    · exact l.marked he a c s (by omega) hn h bz bp bq f
    exact l.fork_more he a c s hm hn h w bz bp bq f
  have hzC : compOf H z ∈ comps H := mem_comps.mpr ⟨z,hz,rfl⟩
  have ex : ∃ B ∈ comps H, compOf H z ≠ B := by
    by_contra! h
    have eq : comps H = {compOf H z} := Finset.Subset.antisymm
      (fun B hb => Finset.mem_singleton.mpr (h B hb).symm) (Finset.singleton_subset_iff.mpr hzC)
    apply c (connected_of_ncomp a.inA (by rw [ncomp_eq_card_comps,eq,Finset.card_singleton]))
  obtain ⟨B,hB,ne⟩ := ex
  obtain ⟨w,hw,hwB⟩ := met_point (hc hB)
  have av' : ∀ C ∈ comps H, AllAvail C := by
    intro C hC
    have := Finset.card_le_card (isClosedIn_of_mem_comps hC).1
    apply he.avail (a.component hC) (s.component hC) (by omega)
    rw [cost_restrict]
    exact (he.budget a s (by omega) hC).trans h0
  have hu := two_choices a.inA hzC hB ne
    (meet_one (av' _ hzC _ (mem_verts_compOf hz)) (Finset.mem_singleton_self z))
    (meet_one (av' _ hB _ hwB) hw)
  exact weaken hu (by simp)

theorem weight_del_exact (a : InA H) (hx : x ∈ verts H) (b : ℝ → ℕ)
    (hz : (isolates H {x}).card = 0) :
    weight (del H {x}) (remark H (del H {x}) b) + b x = weight H b + 2*deg H x := by
  have hh := weight_remark_balance a (del_subset H {x}) b
  have hs := removed_subset (Finset.singleton_subset_iff.mpr hx)
  have hc := removed_count (Finset.singleton_subset_iff.mpr hx)
  have eq := Finset.eq_of_subset_of_card_le hs (by omega)
  rw [← eq,Finset.sum_singleton,single_loss_eq] at hh
  omega

#print axioms Light.seen128
#print axioms Light.with_pair
end PA757.Review.Psi
