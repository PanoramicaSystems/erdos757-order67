import Small
/- Tight induction including all high points. The induction uses only
   SubcubicInput and the two specified finite inputs.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review
variable {H F D A B C : sys} {x z : ℝ} {e f g h : link}

theorem high_of_not_subcubic (a : Admissible H) (b : slack H ≤ 1)
    (d : ¬ Subcubic H) : ∃ x, deg H x = 4 := by
  unfold Subcubic at d
  push Not at d
  obtain ⟨x,h⟩ := d
  have := one_loss a (mem_verts_of_deg_pos (show 0 < deg H x by omega))
  have := (a.sub (del_subset H {x})).nn
  exact ⟨x,by omega⟩

theorem Demands.touched_ne (s : Demands F D) : (touched F D).Nonempty := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < D.card by rw [s.card]; decide)
  obtain ⟨A,hA⟩ := s.incident he
  exact ⟨A,met_from_touch he hA⟩

theorem sum_tri {α : Type*} [DecidableEq α] {u v w : α} (f : α → ℕ)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∑ i ∈ ({u,v,w} : Finset α), f i = f u + (f v + f w) := by
  rw [Finset.sum_insert (by simp [huv,huw]),Finset.sum_pair hvw]

theorem data_of_leaf (a : Admissible C) (c : Connected C) (b : slack C = 0)
    (t : TightData C) (hi : ∃ p ∈ verts C, ∃ q ∈ verts C, Incomp C p q) :
    ((verts C).card = 3 ∧ C.card = 1) ∨ ((verts C).card = 10 ∧ C.card = 7) := by
  obtain ⟨p,hp,q,hq,h⟩ := hi
  have tl := t.2 ((tight_inc a c b hp hq h).2.elim (fun d => ⟨_,d⟩) (fun d => ⟨_,d⟩))
  have tr := t.1
  unfold Num.tightRows at tr
  omega

namespace Raised
variable (k : Raised H F D x)
include k

theorem verts_eq (dx : deg H x = 4) : verts H = insert x (verts F) := by
  apply Eq.symm
  exact Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
    ⟨mem_verts_of_deg_pos (by omega),verts_mono k.sub⟩)
      (by rw [Finset.card_insert_of_notMem k.fresh,k.order])

theorem old_leaf (dx : deg H x = 4) (dz : deg H z = 1) : z ∈ verts F := by
  have hz := mem_verts_of_deg_pos (show 0 < deg H z by omega)
  rw [k.verts_eq dx] at hz
  exact (Finset.mem_insert.mp hz).resolve_left (by rintro rfl; omega)

theorem no_single_leaf (he : e ∈ D) (hf : f ∈ D) (hg : g ∈ D) (ef : e ≠ f)
    (eg : e ≠ g) (fg : f ≠ g) (heB : B ∈ meetingPieces F e) (hfB : B ∈ meetingPieces F f)
    (hgB : B ∈ meetingPieces F g) (h1 : B.card = 1) (hz : z ∈ verts B) :
    deg H z ≠ 1 := by
  intro dz
  have hB := meetingPieces_subset _ _ heB
  have sub := (isClosedIn_of_mem_comps hB).1
  have hz' := verts_mono sub hz
  obtain ⟨p,hp,hp'⟩ := met_point heB
  obtain ⟨q,hq,hq'⟩ := met_point hfB
  obtain ⟨r,hr,hr'⟩ := met_point hgB
  have eq := tri_eq_of_subset (vertices_of_one (k.s.adm.sub sub).ha h1)
    hp' hq' hr' (k.s.disjoint_points he hf ef hp hq) (k.s.disjoint_points he hg eg hp hr)
    (k.s.disjoint_points hf hg fg hq hr)
  rw [← eq] at hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact k.leaf_not_touched hz' dz he hp
  · exact k.leaf_not_touched hz' dz hf hq
  · exact k.leaf_not_touched hz' dz hg hr

theorem tight_pair (sm : SmallInput) (c : Connected H) (b : slack H = 0)
    (dx : deg H x = 4) (eq : comps F = {A,B}) (ne : A ≠ B) (m : Duo F D A B)
    (ta : TightData A) : TightData H := by
  have ha : A ∈ comps F := by rw [eq]; simp
  have hb : B ∈ comps F := by rw [eq]; simp
  have ba := component_tight k.s.adm (k.b.trans b) ha
  obtain ⟨e,f,g,h,m|m⟩ := m
  · exact (k.forbid_tight_two sm m ta ba).elim
  have hv := sum_card_verts_comps k.s.adm.ha.edges_nonempty
  have hm := sum_card_comps k.s.adm.ha.edges_nonempty
  rw [eq,Finset.sum_pair ne] at hv hm
  have nb := vertices_of_one (k.s.adm.sub (isClosedIn_of_mem_comps hb).1).ha m.single
  have mb := m.single
  have hsub := sparse_count k.adm.ha k.adm.hs c.1
  have hno := k.order
  have hmo := k.count
  obtain ⟨nA,clearA⟩ := k.tight_three sm m ta ba (by omega)
  constructor
  · have tt := ta.1
    unfold Num.tightRows at tt
    have mA : A.card = 7 := by omega
    unfold slack at b
    exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))
  · rintro ⟨z,dz⟩
    have hz := k.old_leaf dx dz
    rw [← biUnion_verts_comps k.s.adm.ha,eq] at hz
    obtain ⟨C,hC,hzC⟩ := Finset.mem_biUnion.mp hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hC
    rcases hC with rfl|rfl
    · exact (clearA _ hzC dz).elim
    · obtain ⟨_,hf,hg,hh⟩ := m.m.mem
      exact (k.no_single_leaf hf hg hh m.m.fg m.m.fh m.m.gh m.bf m.bg m.bh mb hzC dz).elim

theorem tight_trio (sm : SmallInput) (c : Connected H) (b : slack H = 0)
    (eq : touched F D = comps F) (h3 : (touched F D).card = 3)
    (ht : Tools F D) (tr : ∀ C ∈ comps F, TightData C) : TightData H := by
  have car : ∀ C ∈ touched F D, ((verts C).card = 3 ∧ C.card = 1 ∧
      ((seen F D C).card = 2 ∨ (seen F D C).card = 3)) ∨
      ((verts C).card = 10 ∧ C.card = 7 ∧ (seen F D C).card = 2) := by
    intro C hC
    have hc := touch_sub hC
    have inc := k.s.three_incompatible h3 hC
    have ca := data_of_leaf (k.s.adm.sub (port_sub hC)) (connected_component k.s.adm.ha hc)
      (component_tight k.s.adm (k.b.trans b) hc) (tr C hc) inc
    have := k.s.three_degrees ht h3 hC
    omega
  obtain ⟨C,hC⟩ := k.s.touched_ne
  obtain ⟨A,B,ab,ac,bc,hABC⟩ := parts_two hC h3
  have sa := car A (by rw [hABC]; simp)
  have sb := car B (by rw [hABC]; simp)
  have sc := car C hC
  have hv := sum_card_verts_comps k.s.adm.ha.edges_nonempty
  have hm := sum_card_comps k.s.adm.ha.edges_nonempty
  have ss := k.s.three_total ht h3
  rw [← eq,hABC,sum_tri _ ab ac bc] at hv hm
  rw [hABC,sum_tri _ ab ac bc] at ss
  have hno := k.order
  have hmo := k.count
  have hh : ((verts H).card = 10 ∧ H.card = 7) ∨ ((verts H).card = 17 ∧ H.card = 13) := by
    omega
  constructor
  · clear sa sb sc
    unfold slack at b
    rcases hh with ⟨h,m⟩ | ⟨h,m⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)))
  · rintro ⟨z,dz⟩
    rcases hh with h|h
    · exact Or.inr h.1
    · exact ((sm H k.adm c b (Or.inr h.1)).2.2.1 h.1 z dz).elim

theorem tight_step (sm : SmallInput) (c : Connected H) (b : slack H = 0)
    (dx : deg H x = 4) (eq : touched F D = comps F) (tr : ∀ C ∈ comps F, TightData C) :
    TightData H := by
  have ht : Tools F D := fun C hC =>
    tool_tight (k.s.adm.sub (port_sub hC)) (connected_component k.s.adm.ha (touch_sub hC))
      (component_tight k.s.adm (k.b.trans b) (touch_sub hC))
  have low := k.s.touched_ne.card_pos
  have big := k.s.size_le
  by_cases h3 : (touched F D).card = 3
  · exact k.tight_trio sm c b eq h3 ht tr
  by_cases h2 : (touched F D).card = 2
  · obtain ⟨A,B,ne,hAB⟩ := Finset.card_eq_two.mp h2
    have e := eq.symm.trans hAB
    rcases k.s.two_classification ht hAB ne with m|m
    · exact k.tight_pair sm c b dx e ne m (tr A (by rw [e]; simp))
    · exact k.tight_pair sm c b dx (by rw [e,Finset.pair_comm]) ne.symm m
        (tr B (by rw [e]; simp))
  obtain ⟨A,hA⟩ := Finset.card_eq_one.mp (show (touched F D).card = 1 by omega)
  have e := eq.symm.trans hA
  have hv := sum_card_verts_comps k.s.adm.ha.edges_nonempty
  have hm := sum_card_comps k.s.adm.ha.edges_nonempty
  rw [e,Finset.sum_singleton] at hv hm
  have row := (tr A (by rw [e]; simp)).1
  unfold Num.tightRows at row
  have := sparse_count k.adm.ha k.adm.hs c.1
  have := k.order
  have := k.count
  exfalso
  omega
end Raised

theorem tight_through (hp : SubcubicInput) (h21 : No21Input) (sm : SmallInput)
    (n : ℕ) (hn : n ≤ 67) : TightThrough n := by
  induction n with
  | zero =>
    intro H a c b hv
    have := sparse_count a.ha a.hs c.1
    exfalso
    omega
  | succ n ih =>
    intro H a c b hv
    by_cases d : Subcubic H
    · exact subcubic_tight hp h21 a c b d (by omega)
    obtain ⟨x,dx⟩ := high_of_not_subcubic a (by omega) d
    have k := raised a (by omega) dx
    refine k.tight_step sm c b dx (Finset.Subset.antisymm touch_sub
      (connected_meeting_links c (del_strict (mem_verts_of_deg_pos (by omega))))) ?_
    intro C hc
    have sub := (isClosedIn_of_mem_comps hc).1
    have := Finset.card_le_card (verts_mono sub)
    have := k.order
    exact ih (by omega) C (k.s.adm.sub sub) (connected_component k.s.adm.ha hc)
      (component_tight k.s.adm (k.b.trans b) hc) (by omega)

#check @tight_through
#print axioms tight_through
end PA757.Review
