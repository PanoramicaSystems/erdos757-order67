import TriLarge
/- Choosing the three contacts away from a specified leaf.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem Failure.avoid (r : Failure F b W) (hc : C ∈ comps F)
    (ht : touched F W = {C}) (two : W.card = 2) (pair : ∀ e ∈ W, e.card = 2)
    (dis : ∀ e ∈ W, ∀ f ∈ W, e ≠ f → Disjoint e f) (u : ℝ) :
    ∃ z p q, Fork C z p q ∧ u ≠ z ∧ u ≠ p ∧ u ≠ q := by
  have hv := verts_subset_meetingFamily r.used.onVerts
  change verts W ⊆ (touched F W).biUnion verts at hv
  rw [ht,Finset.singleton_biUnion] at hv
  have hh : ∀ e ∈ W, C ∈ meetingPieces F e := by
    intro e he
    obtain ⟨x,hx⟩ := r.pairs.ne e he
    exact meeting_of_mem hc hx (hv (mem_verts_of_mem he hx))
  have bad : ¬ CanMeet C W := fun hm => r.bad (Works.single r.pcs.a.inA hh hm)
  have low : ∀ z ∈ verts W, deg C z ≤ 2 := by
    intro z hz
    rw [component_deg hc (hv hz)]
    exact r.low _ (r.used.onVerts hz) (mark_of r.used hz)
  have ex : ∃ e f, W = ({e,f}:sys) ∧ u ∉ f := by
    obtain ⟨e,f,ne,eq⟩ := Finset.card_eq_two.mp two
    have ed : e ∈ W := by rw [eq];simp
    have fd : f ∈ W := by rw [eq];simp
    by_cases hf : u ∈ f
    · exact ⟨f,e,eq.trans (Finset.pair_comm _ _),Finset.disjoint_right.mp (dis e ed f fd ne) hf⟩
    exact ⟨e,f,eq,hf⟩
  obtain ⟨e,f,eq,fu⟩ := ex
  have he : e ∈ W := by simp [eq]
  have hf : f ∈ W := by simp [eq]
  obtain ⟨p,q,pq,rfl⟩ := Finset.card_eq_two.mp (pair _ hf)
  obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp (pair _ he)
  have ez : ∃ z ∈ ({x,y}:link), u ≠ z := by
    by_cases h : u = x
    · exact ⟨y,by simp,h ▸ ne⟩
    exact ⟨x,by simp,h⟩
  obtain ⟨z,hz,uz⟩ := ez
  have hp : p ∈ ({p,q} : link) := by simp
  have hq : q ∈ ({p,q} : link) := by simp
  have hz' := mem_verts_of_mem he hz
  have hp' := mem_verts_of_mem hf hp
  have hq' := mem_verts_of_mem hf hq
  have ip : Incomp C z p := by
    by_contra h
    rw [eq] at bad
    exact bad (pair_meet hz hp h)
  have iq : Incomp C z q := by
    by_contra h
    rw [eq] at bad
    exact bad (pair_meet hz hq h)
  have av := r.pcs.av _ hc _ (hv hz')
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at fu
  refine ⟨z,p,q,⟨hv hz',hv hp',hv hq',low _ hz',low _ hp',low _ hq',
    av.ne_of_incomp ip,av.ne_of_incomp iq,pq,?_,ip,iq⟩,uz,fu⟩
  intro ha
  obtain ⟨hn,g,hg,hpg,hqg⟩ := adj_iff_incident.mp ha
  exact r.free _ hf (pair _ hf) _ hp _ hq (adj_iff_incident.mpr
    ⟨hn,g,(isClosedIn_of_mem_comps hc).1 hg,hpg,hqg⟩)

theorem GrowResult.keep {w : ℝ} (g : GrowResult H z p q y w)
    (du : deg H u = 1) (uz : u ≠ z) (up : u ≠ p) (uq : u ≠ q) :
    deg (twoEdge H z p q y w) u = 1 ∧ u ≠ w := by
  have hv : u ∈ verts H := mem_verts_of_deg_pos (by omega)
  have uy : u ≠ y := fun h => g.fresh (h ▸ hv)
  have uw : u ≠ w := fun h => g.fresh' (Finset.mem_insert_of_mem (h ▸ hv))
  refine ⟨?_,uw⟩
  simpa [twoEdge,deg,Finset.filter_insert,uz,up,uq,uw,uy] using du

structure DoubleLeaf (K H : sys) : Prop where
  a : Allowed H
  c : CutFree H
  two : ∃ x y, deg H x = 1 ∧ deg H y = 1 ∧ x ≠ y
  small : H.card + 3 ≤ K.card
  price : val H ≤ val K - 21

theorem TriFail.small (h : TriFail T F D W b u) (l : Light M N) (m : T.card + 2 ≤ M)
    (n : T.card + 2 < N) (s : Post K T D b u) (two : W.card = 2) :
    ∃ H, DoubleLeaf K H := by
  obtain ⟨C,hc,ht,_,hw,z,p,q,hf⟩ := h.r.one_piece two
  have hv := verts_subset_meetingFamily h.r.used.onVerts
  change verts W ⊆ (touched F W).biUnion verts at hv
  rw [ht,Finset.singleton_biUnion] at hv
  have none : Disjoint W (T \ F) := Finset.disjoint_left.mpr fun _ he hj =>
    h.sp.crosses _ hj C hc ((edge_subset_verts he).trans hv)
  have sub : W ⊆ D := fun _ he => (Finset.mem_union.mp (h.sub he)).resolve_right
    (Finset.disjoint_left.mp none he)
  have pair : ∀ e ∈ W, e.card = 2 := fun _ he => h.tr.pair _ (sub he)
  have ex := extra_joins h.sp h.c h.hj h.tr.used h.sub none
  have sz : 2 * W.card ≤ size W := pair_size_lower fun _ he => (pair _ he).ge
  have on := h.r.one
  have price := h.r.pcs.budget hc
  have bill := (cost_split s.a.inA h.sp).trans s.price
  have mx := h.max
  have small := h.sp.component_card_le hc
  have sf := Finset.card_le_card h.sp.sub
  have ac := h.r.pcs.a.component hc
  have cc := h.r.pcs.free _ hc
  have p0 := cost_eq C (remark T F b)
  have above : 84 ≤ val C := by
    by_contra! v
    exact l.simple ac cc (by omega) (by omega) (by omega) hf
  have du := (h.r.pcs.with_leaf l (by omega) (by omega) h.du hc).2.resolve_right (by omega)
  obtain ⟨z,p,q,g,uz,up,uq⟩ := h.r.avoid hc ht two pair (fun _ e _ f =>
    s.dis _ (sub e) _ (sub f)) u
  obtain ⟨y,w,j⟩ := fork_result g ac cc.connected
  obtain ⟨leaf,ne⟩ := j.keep du uz up uq
  have := s.small
  have := j.bound
  exact ⟨_,j.allowed,j.free cc,⟨u,w,leaf,j.leaf,ne⟩,by rw [j.card];omega,by omega⟩

#print axioms TriFail.small
end PA757.Review.Psi
