import Next
/- A restored centre can acquire only two singles, one ten, one single
   or nothing. Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review
variable {H F D P A B C : sys} {I : Finset ℝ} {x : ℝ} {e f g h : link}

open scoped Classical in
noncomputable def crossings (H C : sys) (x : ℝ) :=
  (spokes H x).filter (fun e => ¬ Disjoint e (verts C))

theorem crossings_iff : e ∈ crossings H C x ↔ e ∈ H ∧ x ∈ e ∧ ¬ Disjoint e (verts C) := by
  classical
  simp only [crossings,Finset.mem_filter,spokes_iff,and_assoc]

theorem Demands.trio (s : Demands F D) (ht : Tools F D) (hp : P ∈ touched F D)
    (bp : slack P = 1) (h3 : (touched F D).card = 3) :
    (seen F D P).card = 2 ∧ ∀ C ∈ (touched F D).erase P, C.card = 1 := by
  have hm := not_single (s.adm.sub (port_sub hp)).ha bp
  have h := s.three_degrees ht h3 hp
  have h2 : (seen F D P).card = 2 := by omega
  refine ⟨h2,?_⟩
  obtain ⟨A,B,ab,ap,bp',eq⟩ := parts_two hp h3
  have ha := s.three_degrees ht h3 (show A ∈ touched F D by rw [eq]; simp)
  have hb := s.three_degrees ht h3 (show B ∈ touched F D by rw [eq]; simp)
  have sum := s.three_total ht h3
  rw [eq,sum_tri _ ab ap bp'] at sum
  intro C hc
  obtain ⟨ne,hc⟩ := Finset.mem_erase.mp hc
  rw [eq] at hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl|rfl|heq
  · omega
  · omega
  exact (ne heq).elim

theorem TwoCross.small_opposite (m : TwoCross F D P C e f g h)
    (s : Demands F D) (bc : slack C = 0) (tr : TightData C) :
    ((verts C).card = 3 ∧ C.card = 1) ∨ ((verts C).card = 10 ∧ C.card = 7) := by
  have hc := meetingPieces_subset _ _ m.bg
  obtain ⟨p,hp,hp'⟩ := met_point m.bg
  obtain ⟨q,hq,hq'⟩ := met_point m.bh
  have hi : Incomp C p q := Classical.byContradiction (fun hn => m.badB (pair_meet hp hq hn))
  exact data_of_leaf (s.adm.sub (isClosedIn_of_mem_comps hc).1) (connected_component s.adm.ha hc)
    bc tr ⟨_,hp',_,hq',hi⟩

namespace Stage
variable (d : Stage H I P)
include d

theorem two_bound (hx : x ∈ I) : (satellites H I P x).card ≤ 2 := by
  obtain ⟨D,k,eq⟩ := d.single hx
  have h := k.s.size_le
  rw [eq] at h
  have := Finset.card_erase_add_one (d.pf hx)
  unfold satellites
  omega

theorem tools_of_other (tr : TightThrough 67) (np : (verts P).card ≠ 8)
    (hc : C ∈ comps (del H I)) (ne : C ≠ P)
    (_eq : touched (del H I) D = fan H I x) : Tools (del H I) D := by
  have cb := connected_component d.residual.ha hc
  have ab := d.residual.sub (isClosedIn_of_mem_comps hc).1
  have nc := sparse_count ab.ha ab.hs cb.1
  have dis := disjoint_verts_of_comps d.hp hc ne.symm
  have hs := Finset.union_subset (verts_mono (isClosedIn_of_mem_comps d.hp).1)
    (verts_mono (isClosedIn_of_mem_comps hc).1)
  have h := Finset.card_le_card (hs.trans (verts_mono (del_subset H I)))
  rw [Finset.card_union_of_disjoint dis,d.n] at h
  intro A ha
  have ha' := touch_sub ha
  by_cases heq : A = P
  · subst A
    exact tool_positive (leaf_input tr) d.padm d.pconn d.bp (by omega) np
  exact tool_tight (d.residual.sub (port_sub ha)) (connected_component d.residual.ha ha')
    (d.tight ha' heq)

theorem crossing_bound (hx : x ∈ I)
    (k : Raised (del H (I \ {x})) (del H I) D x)
    (ne : C ≠ P) (m : TwoCross (del H I) D P C e f g h) : (crossings H C x).card ≤ 2 := by
  have hs : ({x} : Finset ℝ) ⊆ I := Finset.singleton_subset_iff.mpr hx
  have hc := meetingPieces_subset _ _ m.bg
  have sub : crossings H C x ⊆ {insert x g, insert x h} := by
    intro E hE
    obtain ⟨hE,hxE,hd⟩ := crossings_iff.mp hE
    have hh := spoke_survives d.hi (Finset.mem_singleton_self x) hs hE hxE
    have hn : E ∉ del H I := fun h' => Finset.disjoint_left.mp (Finset.mem_filter.mp h').2 hxE hx
    obtain ⟨L,hL,rfl⟩ := k.all _ hh hn
    obtain ⟨p,hp,hp'⟩ := Finset.not_disjoint_iff.mp hd
    have hpne : p ≠ x := fun h0 => k.fresh (h0 ▸ verts_mono (isClosedIn_of_mem_comps hc).1 hp')
    have hmeet := meeting_of_mem hc ((Finset.mem_insert.mp hp).resolve_left hpne) hp'
    rw [m.m.eq] at hL
    simp only [Finset.mem_insert,Finset.mem_singleton] at hL
    rcases hL with rfl|rfl|rfl|rfl
    · exact (ne (Finset.mem_singleton.mp (m.loop1 ▸ hmeet))).elim
    · exact (ne (Finset.mem_singleton.mp (m.loop2 ▸ hmeet))).elim
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact (Finset.card_le_card sub).trans (by
    have := Finset.card_insert_le (insert x g) ({insert x h} : sys)
    simpa using this)

theorem satellite (sm : SmallInput) (tr : TightThrough 67) (np : (verts P).card ≠ 8)
    (hx : x ∈ I) (hC : C ∈ satellites H I P x) :
    ((verts C).card = 3 ∧ C.card = 1) ∨
    ((verts C).card = 10 ∧ C.card = 7 ∧ satellites H I P x = {C} ∧
      (crossings H C x).card ≤ 2) := by
  obtain ⟨ne,hc,_⟩ := sat_iff.mp hC
  have ac := d.residual.sub (isClosedIn_of_mem_comps hc).1
  have bc := d.tight hc ne
  have tc := d.data tr hc ne
  obtain ⟨D,k,eq⟩ := d.single hx
  have ht := d.tools_of_other tr np hc ne eq
  have hp : P ∈ touched (del H I) D := by rw [eq]; exact d.pf hx
  have hC' : C ∈ (touched (del H I) D).erase P := by rw [eq]; exact hC
  have low := Finset.card_erase_add_one hp
  have high := k.s.size_le
  have pos := Finset.card_pos.mpr (show ((touched (del H I) D).erase P).Nonempty from ⟨_,hC'⟩)
  by_cases h3 : (touched (del H I) D).card = 3
  · have hm := (k.s.trio ht hp d.bp h3).2 _ hC'
    exact Or.inl ⟨vertices_of_one ac.ha hm,hm⟩
  have hs : (touched (del H I) D).erase P = {C} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hC')
      (by rw [Finset.card_singleton]; omega)).symm
  have hab : touched (del H I) D = {P,C} := by rw [← hs,Finset.insert_erase hp]
  rcases k.s.two_classification ht hab ne.symm with ⟨e,f,g,h,m|m⟩|⟨e,f,g,h,m|m⟩
  · rcases m.small_opposite k.s bc tc with r|⟨hn,hm⟩
    · exact Or.inl r
    rw [eq] at hs
    exact Or.inr ⟨hn,hm,hs,d.crossing_bound hx k ne m⟩
  · exact Or.inl ⟨vertices_of_one ac.ha m.single,m.single⟩
  · exact (k.forbid_tight_two sm m tc bc).elim
  · have := not_single d.padm.ha d.bp
    have := m.single
    omega

end Stage
#print axioms Stage.satellite
end PA757.Review
