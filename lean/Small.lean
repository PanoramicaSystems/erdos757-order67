import Duo
/- The exact finite requests used in the high-point proof.
   See proof/Finite.md for their verification outside Lean.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review
variable {H F D A B : sys} {e f g h : link} {x p q r z : ℝ}

def PQR (A : sys) : Prop :=
  ∀ (x : ℝ) (e f : link) (p q : ℝ), x ∉ verts A →
  e.card = 2 → f.card = 2 → e ⊆ verts A → f ⊆ verts A →
  p ∈ verts A → q ∈ verts A → p ≠ q → Disjoint e f →
  p ∉ e → p ∉ f → q ∉ e → q ∉ f →
  Admissible (insert (insert x e) (insert (insert x f) A)) →
  CanMeet A {e,f,{p,q}}

def P32 (A : sys) : Prop :=
  ∀ (e : link) (p q r : ℝ), e.card = 2 → e ⊆ verts A →
  (∀ u ∈ e, ∀ v ∈ e, ¬ (adjGraph A).Adj u v) →
  p ∈ verts A → q ∈ verts A → r ∈ verts A →
  p ≠ q → p ≠ r → q ≠ r → p ∉ e → q ∉ e → r ∉ e →
  ((verts A).card = 17 ∨ ∃ z, deg A z = 1 ∧ z ∉ e ∧ z ≠ p ∧ z ≠ q ∧ z ≠ r) →
  CanMeet A {e,{p},{q}} ∨ CanMeet A {e,{p},{r}} ∨ CanMeet A {e,{q},{r}}

def SmallInput : Prop :=
  ∀ A : sys, Admissible A → Connected A → slack A = 0 →
  ((verts A).card = 10 ∨ (verts A).card = 17) →
  PQR A ∧ P32 A ∧ ((verts A).card = 17 → ∀ f, deg A f ≠ 1) ∧
    ((verts A).card = 10 → (leaves A).card ≤ 1)

structure Raised (H F D : sys) (x : ℝ) : Prop where
  adm : Admissible H
  sub : F ⊆ H
  fresh : x ∉ verts F
  order : (verts F).card + 1 = (verts H).card
  count : F.card + 4 = H.card
  t : tau F + 1 = tau H
  b : slack F = slack H
  s : Demands F D
  add : ∀ e ∈ D, insert x e ∈ H
  all : ∀ e ∈ H, e ∉ F → ∃ P ∈ D, e = insert x P

theorem raised (a : Admissible H) (b : slack H ≤ 1) (d : deg H x = 4) :
    Raised H (del H {x}) (linkDemands H (del H {x})) x := by
  have hd : HighSet H {x} := by simp [HighSet,d]
  obtain ⟨v,m,t,hb,_⟩ := deletion a.ha a.hs b hd
  rw [Finset.card_singleton] at v m t
  have hf : x ∉ verts (del H {x}) := fun h =>
    Finset.disjoint_left.mp (disjoint_verts_del H {x}) h (by simp)
  have s := demand_of_high a b d
  have restore : ∀ f ∈ H \ del H {x}, f = insert x (f ∩ verts (del H {x})) := by
    intro f hf'
    have hn : x ∉ f ∩ verts (del H {x}) := fun h => hf (Finset.mem_inter.mp h).2
    exact (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨spoke hf',Finset.inter_subset_left⟩)
      (by rw [Finset.card_insert_of_notMem hn,s.pairs _ (linkDemands_mem.mpr ⟨f,hf',rfl⟩),
            a.ha.1.card3 f (Finset.mem_sdiff.mp hf').1])).symm
  refine ⟨a,del_subset H {x},hf,v,by omega,t,hb,s,?_,?_⟩
  · intro e he
    obtain ⟨f,hf',rfl⟩ := linkDemands_mem.mp he
    rw [← restore f hf']
    exact (Finset.mem_sdiff.mp hf').1
  · intro e he hn
    have h := Finset.mem_sdiff.mpr ⟨he,hn⟩
    exact ⟨_,linkDemands_mem.mpr ⟨e,h,rfl⟩,restore e h⟩

theorem weak_three (hp : p ∈ f) (hq : q ∈ g) (h : CanMeet A {e,{p},{q}}) :
    CanMeet A {e,f,g} := by
  obtain ⟨T,hT,hit⟩ := h
  refine ⟨T,hT,?_⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact hit _ (Finset.mem_insert_self _ _)
  · obtain ⟨z,hz⟩ := hit {p} (by simp)
    obtain ⟨hz,hz'⟩ := Finset.mem_inter.mp hz
    exact ⟨z,Finset.mem_inter.mpr ⟨(Finset.mem_singleton.mp hz).symm ▸ hp,hz'⟩⟩
  · obtain ⟨z,hz⟩ := hit {q} (by simp)
    obtain ⟨hz,hz'⟩ := Finset.mem_inter.mp hz
    exact ⟨z,Finset.mem_inter.mpr ⟨(Finset.mem_singleton.mp hz).symm ▸ hq,hz'⟩⟩

theorem weak_pair (hp : p ∈ g) (hq : q ∈ h) (hu : CanMeet A {e,f,{p,q}}) :
    CanMeet A {e,f,g} ∨ CanMeet A {e,f,h} := by
  obtain ⟨T,hT,hit⟩ := hu
  have aux : ∀ L : link, (L ∩ T).Nonempty → CanMeet A {e,f,L} := by
    intro L hl
    refine ⟨T,hT,?_⟩
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact hit _ (Finset.mem_insert_self _ _)
    · exact hit _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact hl
  obtain ⟨z,hz⟩ := hit {p,q} (by simp)
  obtain ⟨hz,hzt⟩ := Finset.mem_inter.mp hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact Or.inl (aux _ ⟨_,Finset.mem_inter.mpr ⟨hp,hzt⟩⟩)
  · exact Or.inr (aux _ ⟨_,Finset.mem_inter.mpr ⟨hq,hzt⟩⟩)

theorem in_ten_seventeen (rows : TightData A) (hr : A.card + 3 ≤ (verts A).card) :
    (verts A).card = 10 ∨ (verts A).card = 17 := by
  have h := rows.1
  unfold Num.tightRows at h
  omega

namespace Raised
variable (k : Raised H F D x)
include k

theorem inside (he : e ∈ D) (hl : meetingPieces F e = {A}) : e ⊆ verts A :=
  loop_inside ((edge_subset_verts he).trans k.s.sub) hl

theorem not_in (he : e ∈ D) (hf : f ∈ D) (hn : e ≠ f) (hp : p ∈ e) : p ∉ f :=
  Finset.disjoint_left.mp (k.s.dis e he f hf hn) hp

theorem subPair (m : TwoCross F D A B e f g h) :
    Admissible (insert (insert x e) (insert (insert x f) A)) ∧
    A.card + 3 ≤ (verts A).card := by
  have he := m.m.mem.1
  have hf := m.m.mem.2.1
  have hA := meetingPieces_subset F e (show A ∈ meetingPieces F e by rw [m.loop1]; simp)
  have sub := (isClosedIn_of_mem_comps hA).1
  have hsub := sub.trans k.sub
  have sub' : insert (insert x e) (insert (insert x f) A) ⊆ H :=
    Finset.insert_subset_iff.mpr ⟨k.add e he,Finset.insert_subset_iff.mpr ⟨k.add f hf,hsub⟩⟩
  have a := k.adm.sub sub'
  refine ⟨a,?_⟩
  have hx : x ∉ verts A := fun h => k.fresh (verts_mono sub h)
  have hxe : x ∉ e := fun h => hx (k.inside he m.loop1 h)
  have hxf : x ∉ f := fun h => hx (k.inside hf m.loop2 h)
  have ne : insert x e ≠ insert x f := by
    intro h
    have hh := congrArg (fun L : link => L.erase x) h
    simp [hxe,hxf] at hh
    exact m.m.ef hh
  have h1 : insert x e ∉ insert (insert x f) A := by
    simp [ne,fresh_notMem hx (show x ∈ insert x e by simp)]
  have h2 : insert x f ∉ A := fresh_notMem hx (by simp)
  have hcount := sparse_count a.ha a.hs (Finset.insert_nonempty _ _)
  rw [Finset.card_insert_of_notMem h1,Finset.card_insert_of_notMem h2] at hcount
  have hv : verts (insert (insert x e) (insert (insert x f) A)) ⊆ insert x (verts A) := by
    rw [verts_insert,verts_insert]
    exact Finset.union_subset (Finset.insert_subset_insert x (k.inside he m.loop1))
      (Finset.union_subset (Finset.insert_subset_insert x (k.inside hf m.loop2)) (Finset.subset_insert _ _))
  have hv' := (Finset.card_le_card hv).trans (Finset.card_insert_le x (verts A))
  omega

theorem forbid_tight_two (sm : SmallInput) (m : TwoCross F D A B e f g h)
    (rows : TightData A) (b : slack A = 0) : False := by
  obtain ⟨adm,hsize⟩ := k.subPair m
  obtain ⟨he,hf,hg,hh⟩ := m.m.mem
  have ha := meetingPieces_subset _ _ m.ag
  have sub := (isClosedIn_of_mem_comps ha).1
  obtain ⟨p,hp,hp'⟩ := met_point m.ag
  obtain ⟨q,hq,hq'⟩ := met_point m.ah
  have small := (sm A (k.s.adm.sub sub) (connected_component k.s.adm.ha ha)
    b (in_ten_seventeen rows hsize)).1
  have h := small x e f p q (fun h => k.fresh (verts_mono sub h))
    (k.s.pairs _ he) (k.s.pairs _ hf) (k.inside he m.loop1) (k.inside hf m.loop2)
    hp' hq' (k.s.disjoint_points hg hh m.m.gh hp hq)
    (k.s.dis _ he _ hf m.m.ef) (k.not_in hg he m.m.eg.symm hp)
    (k.not_in hg hf m.m.fg.symm hp) (k.not_in hh he m.m.eh.symm hq)
    (k.not_in hh hf m.m.fh.symm hq) adm
  exact (weak_pair hp hq h).elim m.no1 m.no2

theorem leaf_not_touched (hz : z ∈ verts F) (dz : deg H z = 1) (he : e ∈ D) : z ∉ e := by
  obtain ⟨g,hg,hzg⟩ := in_verts_iff.mp hz
  intro h
  have eq := leaf_only dz (k.sub hg) hzg (k.add e he) (Finset.mem_insert_of_mem h)
  have hx : x ∈ g := eq ▸ Finset.mem_insert_self _ _
  exact k.fresh (mem_verts_of_mem hg hx)

/-- Failure forces A to be a ten. All its leaves are consumed. -/
theorem tight_three (sm : SmallInput) (m : ThreeCross F D A B e f g h)
    (rows : TightData A) (b : slack A = 0) (hr : A.card + 3 ≤ (verts A).card) :
    (verts A).card = 10 ∧ ∀ z ∈ verts A, deg H z ≠ 1 := by
  obtain ⟨he,hf,hg,hh⟩ := m.m.mem
  have ha := meetingPieces_subset _ _ m.ag
  have sub := (isClosedIn_of_mem_comps ha).1
  obtain ⟨p,hp,hp'⟩ := met_point m.af
  obtain ⟨q,hq,hq'⟩ := met_point m.ag
  obtain ⟨r,hr',hrr⟩ := met_point m.ah
  have hsize := in_ten_seventeen rows hr
  have test := (sm A (k.s.adm.sub sub) (connected_component k.s.adm.ha ha) b hsize).2.1
  have hn : ∀ u ∈ e, ∀ v ∈ e, ¬ (adjGraph A).Adj u v := by
    intro u hu v hv had
    obtain ⟨huv,T,hT,hut,hvt⟩ := adj_iff_incident.mp had
    exact k.s.free _ he _ hu _ hv (adj_iff_incident.mpr ⟨huv,T,sub hT,hut,hvt⟩)
  have fail := test e p q r (k.s.pairs _ he) (k.inside he m.loop1) hn hp' hq' hrr
    (k.s.disjoint_points hf hg m.m.fg hp hq) (k.s.disjoint_points hf hh m.m.fh hp hr')
    (k.s.disjoint_points hg hh m.m.gh hq hr') (k.not_in hf he m.m.ef.symm hp)
    (k.not_in hg he m.m.eg.symm hq) (k.not_in hh he m.m.eh.symm hr')
  have no : ¬ ((verts A).card = 17 ∨ ∃ z, deg A z = 1 ∧ z ∉ e ∧ z ≠ p ∧ z ≠ q ∧ z ≠ r) := by
    intro h
    rcases fail h with y|y|y
    · exact m.no1 (weak_three hp hq y)
    · exact m.no2 (weak_three hp hr' y)
    · exact m.no3 (weak_three hq hr' y)
  refine ⟨hsize.resolve_right (fun h => no (Or.inl h)),?_⟩
  intro z hz dz
  have hzF := verts_mono sub hz
  have dl : deg A z = 1 := by
    have := (deg_mono (sub.trans k.sub) z)
    have := one_le_deg hz
    omega
  exact no (Or.inr ⟨z,dl,k.leaf_not_touched hzF dz he,
    fun eq => k.leaf_not_touched hzF dz hf (eq.symm ▸ hp),
    fun eq => k.leaf_not_touched hzF dz hg (eq.symm ▸ hq),
    fun eq => k.leaf_not_touched hzF dz hh (eq.symm ▸ hr')⟩)

end Raised
#print axioms Raised.forbid_tight_two
#print axioms Raised.tight_three
end PA757.Review
