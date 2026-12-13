import Three
/- Four crossing links cannot fail on a tight component and a component
   admitting the point-and-pair tool. -/
open E757
namespace PA757.Review
variable {F D A B C : sys} {e f g h : link}

structure Quad (D : sys) (e f g h : link) : Prop where
  eq : D = {e,f,g,h}
  ef : e ≠ f
  eg : e ≠ g
  eh : e ≠ h
  fg : f ≠ g
  fh : f ≠ h
  gh : g ≠ h

namespace Quad
theorem mem (m : Quad D e f g h) : e ∈ D ∧ f ∈ D ∧ g ∈ D ∧ h ∈ D := by simp [m.eq]
theorem cov (m : Quad D e f g h) : D ⊆ ({e,f} : sys) ∪ {g,h} := by
  intro i hi
  rw [m.eq] at hi
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at *
  tauto
theorem swap12 (m : Quad D e f g h) : Quad D f e g h := by
  refine ⟨?_,m.ef.symm,m.fg,m.fh,m.eg,m.eh,m.gh⟩
  rw [m.eq,Finset.insert_comm e f]
theorem swap23 (m : Quad D e f g h) : Quad D e g f h := by
  refine ⟨?_,m.eg,m.ef,m.eh,m.fg.symm,m.gh,m.fh⟩
  rw [m.eq,Finset.insert_comm f g]
theorem swap34 (m : Quad D e f g h) : Quad D e f h g := by
  refine ⟨?_,m.ef,m.eh,m.eg,m.fh,m.fg,m.gh.symm⟩
  rw [m.eq,Finset.pair_comm g h]
theorem turn (m : Quad D e f g h) : Quad D g h e f :=
  m.swap23.swap12.swap34.swap23
theorem split (m : Quad D e f g h) : D ⊆ ({e,f,g} : sys) ∪ {h} := by
  intro i hi
  rw [m.eq] at hi
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at *
  tauto
end Quad

theorem meet_swap : CanMeet C {e,f} → CanMeet C {f,e} := by
  rw [Finset.pair_comm]
  exact id

def FullContact (F D A : sys) := ∀ e ∈ D, A ∈ meetingPieces F e

namespace Demands
variable (s : Demands F D)
include s

theorem four_list (he : e ∈ D) (hf : f ∈ D) (hne : e ≠ f) :
    ∃ g h, Quad D e f g h := by
  have sub : ({e,f} : sys) ⊆ D := by simp [Finset.insert_subset_iff,he,hf]
  have hcard := Finset.card_sdiff_add_card_eq_card sub
  rw [Finset.card_pair hne,s.card] at hcard
  obtain ⟨g,h,hgh,eq⟩ := Finset.card_eq_two.mp (show (D \ {e,f}).card = 2 by omega)
  have h1 : g ∈ D \ {e,f} := by rw [eq]; simp
  have h2 : h ∈ D \ {e,f} := by rw [eq]; simp
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or] at h1 h2
  refine ⟨g,h,?_,hne,Ne.symm h1.2.1,Ne.symm h2.2.1,Ne.symm h1.2.2,Ne.symm h2.2.2,hgh⟩
  have h := Finset.sdiff_union_of_subset sub
  rw [eq] at h
  exact h.symm.trans (by ext i; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto)

theorem full_hit (ha : FullContact F D A) : A ∈ touched F D := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < D.card by rw [s.card]; omega)
  exact met_from_touch he (ha e he)

theorem full_nontrivial (ha : FullContact F D A) : 1 < A.card := by
  have hc := s.full_hit ha
  have hh := (nonempty_of_mem_comps (touch_sub hc)).card_pos
  have eq : seen F D A = D := Finset.Subset.antisymm seen_sub
    (fun e he => seen_iff.mpr ⟨he,ha e he⟩)
  have hl := s.seen_le A
  rw [eq,s.card] at hl
  by_contra! h
  have := vertices_of_one (s.adm.sub (port_sub hc)).ha (by omega)
  omega

theorem no_double (ha : A ∈ touched F D) (hb : B ∈ touched F D) (hne : A ≠ B)
    (m : Quad D e f g h) (hu : CanMeet A {e,f}) : ¬ CanMeet B {g,h} :=
  fun hv => s.bad (demand_mono
    (two_choices s.adm.ha (touch_sub ha) (touch_sub hb) hne hu hv) m.cov)

theorem full_nochain (ht : Tools F D) (ha : FullContact F D A)
    (he : e ∈ D) (hf : f ∈ D) (hg : g ∈ D) (hh : h ∈ D)
    (fg : f ≠ g) (eh : e ≠ h)
    (b1 : ¬ CanMeet A {e,f}) (b2 : ¬ CanMeet A {e,g})
    (b3 : ¬ CanMeet A {f,h}) : False :=
  s.no_chain (ht A (s.full_hit ha)) (s.full_hit ha) (s.full_nontrivial ha)
    he hf hg hh (ha _ he) (ha _ hf) (ha _ hg) (ha _ hh) fg eh b1 b2 b3

theorem full_three (ha : FullContact F D A) (hb : slack A = 0)
    (m : Quad D e f g h) (b1 : ¬ CanMeet A {e,f}) (b2 : ¬ CanMeet A {e,g})
    (b3 : ¬ CanMeet A {e,h}) : False := by
  obtain ⟨he,hf,hg,hh⟩ := m.mem
  obtain ⟨x,hx,hx'⟩ := met_point (ha _ he)
  obtain ⟨y,hy,hy'⟩ := met_point (ha _ hf)
  obtain ⟨z,hz,hz'⟩ := met_point (ha _ hg)
  obtain ⟨p,hp,hp'⟩ := met_point (ha _ hh)
  have a := s.adm.sub (port_sub (s.full_hit ha))
  have c := connected_component s.adm.ha (touch_sub (s.full_hit ha))
  have xy : Incomp A x y := Classical.byContradiction fun h => b1 (pair_meet hx hy h)
  have xz : Incomp A x z := Classical.byContradiction fun h => b2 (pair_meet hx hz h)
  have xp : Incomp A x p := Classical.byContradiction fun h => b3 (pair_meet hx hp h)
  have yz := s.disjoint_points hf hg m.fg hy hz
  have yp := s.disjoint_points hf hh m.fh hy hp
  have zp := s.disjoint_points hg hh m.gh hz hp
  have d := two_bad_leaf a (by omega) hx' hy' hz' yz xy xz
  obtain ⟨nxy,l,hl,hxl,hyl⟩ := adj_iff_incident.mp (tight_inc a c hb hx' hy' xy).1
  obtain ⟨nxz,i,hi,hxi,hzi⟩ := adj_iff_incident.mp (tight_inc a c hb hx' hz' xz).1
  obtain ⟨nxp,j,hj,hxj,hpj⟩ := adj_iff_incident.mp (tight_inc a c hb hx' hp' xp).1
  have hzl := leaf_only d hl hxl hi hxi ▸ hzi
  have hpl := leaf_only d hl hxl hj hxj ▸ hpj
  have eq := tri_eq_of_subset (a.ha.1.card3 _ hl) hxl hyl hzl nxy nxz yz
  rw [← eq] at hpl
  simp [nxp.symm,yp.symm,zp.symm] at hpl

theorem full_fork (ht : Tools F D) (ha : FullContact F D A) (hb : FullContact F D B)
    (hn : A ≠ B) (sl : slack B = 0) (m : Quad D e f g h)
    (b1 : ¬ CanMeet B {e,f}) (b2 : ¬ CanMeet B {e,g}) : False := by
  obtain ⟨he,hf,hg,hh⟩ := m.mem
  have x1 : CanMeet B {e,h} :=
    Classical.byContradiction (s.full_three hb sl m b1 b2)
  have x2 : CanMeet B {f,h} :=
    Classical.byContradiction (s.full_nochain ht hb he hf hg hh m.fg m.eh b1 b2)
  have x3 : CanMeet B {g,h} :=
    Classical.byContradiction (s.full_nochain ht hb he hg hf hh m.fg.symm m.eh b2 b1)
  have n := fun {i j k l} (t : Quad D i j k l) (y : CanMeet B {i,j}) =>
    s.no_double (s.full_hit hb) (s.full_hit ha) hn.symm t y
  have neg : ¬ CanMeet A {f,g} := n m.swap23.swap34.swap23.swap34 x1
  have neg' : ¬ CanMeet A {e,g} := n m.swap23.turn x2
  have neg'' : ¬ CanMeet A {e,f} := n m.turn x3
  exact s.full_nochain ht ha he hf hg hg m.fg m.eg neg'' neg' neg

theorem full_one_bad (ht : Tools F D) (ha : FullContact F D A) (hb : FullContact F D B)
    (hn : A ≠ B) (sl : slack B = 0) (m : Quad D e f g h)
    (b1 : ¬ CanMeet B {e,f}) : False := by
  obtain ⟨he,hf,hg,hh⟩ := m.mem
  have n := fun {i j k l} (t : Quad D i j k l) (y : CanMeet B {i,j}) =>
    s.no_double (s.full_hit hb) (s.full_hit ha) hn.symm t y
  have y1 : CanMeet B {e,g} := Classical.byContradiction (s.full_fork ht ha hb hn sl m b1)
  have y2 : CanMeet B {e,h} := Classical.byContradiction (s.full_fork ht ha hb hn sl m.swap34 b1)
  have y3 : CanMeet B {f,g} := Classical.byContradiction
    (s.full_fork ht ha hb hn sl m.swap12 (fun hz => b1 (meet_swap hz)))
  have bfh : ¬ CanMeet A {f,h} := n m.swap23 y1
  have bfg : ¬ CanMeet A {f,g} := n m.swap34.swap23 y2
  have beh : ¬ CanMeet A {e,h} := n m.swap12.swap23 y3
  exact s.full_nochain ht ha hf hh hg he m.gh.symm m.ef.symm bfh bfg
    (fun ht => beh (meet_swap ht))

theorem all_cross (ht : Tools F D) (ha : FullContact F D A) (hb : FullContact F D B)
    (hn : A ≠ B) (sl : slack B = 0) : False := by
  obtain ⟨e,he,f,hf,hne⟩ := Finset.one_lt_card.mp (show 1 < D.card by rw [s.card]; omega)
  obtain ⟨g,h,m⟩ := s.four_list he hf hne
  have negative : ∀ {i j k l : link}, Quad D i j k l → ¬ CanMeet A {i,j} := by
    intro i j k l mh hit
    exact s.full_one_bad ht ha hb hn sl mh.turn
      (s.no_double (s.full_hit ha) (s.full_hit hb) hn mh hit)
  exact s.full_nochain ht ha he hf m.mem.2.2.1 m.mem.2.2.1 m.fg m.eg
    (negative m) (negative m.swap23) (negative m.swap12.swap23)
end Demands
#print axioms Demands.all_cross
end PA757.Review
