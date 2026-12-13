import Tight
/- Starting component and restoration of independent high points.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 Erdos757EightFifteenths
namespace PA757.Review
variable {H P C F : sys} {I J S : Finset ℝ} {x y : ℝ} {e : link}

def Near (H : sys) (x : ℝ) (C : sys) : Prop :=
  ∃ e ∈ H, x ∈ e ∧ ¬ Disjoint e (verts C)
noncomputable def spokes (H : sys) (x : ℝ) := H.filter (x ∈ ·)
open scoped Classical in
noncomputable def fan (H : sys) (I : Finset ℝ) (x : ℝ) :=
  (comps (del H I)).filter (Near H x)
noncomputable def satellites (H : sys) (I : Finset ℝ) (P : sys) (x : ℝ) :=
  (fan H I x).erase P
noncomputable def extension (H : sys) (I : Finset ℝ) (P : sys) (x : ℝ) :=
  spokes H x ∪ (satellites H I P x).biUnion id
noncomputable def pieces (H : sys) (I : Finset ℝ) (P : sys) (S : Finset ℝ) :=
  insert P (S.biUnion (satellites H I P))

structure Stage (H : sys) (I : Finset ℝ) (P : sys) : Prop where
  a : Admissible H
  c : Connected H
  b : slack H = 1
  n : (verts H).card = 67
  m : H.card = 65
  hi : HighSet H I
  hp : P ∈ comps (del H I)
  bp : slack P = 1
  hw : WeightBound P
  near : ∀ x ∈ I, Near H x P

theorem fan_iff : C ∈ fan H I x ↔ C ∈ comps (del H I) ∧ Near H x C := by
  classical
  exact Finset.mem_filter

theorem sat_iff : C ∈ satellites H I P x ↔ C ≠ P ∧ C ∈ comps (del H I) ∧ Near H x C :=
  Finset.mem_erase.trans (and_congr_right fun _ => fan_iff)

theorem pieces_iff : C ∈ pieces H I P S ↔ C = P ∨ ∃ x ∈ S, C ∈ satellites H I P x :=
  Finset.mem_insert.trans (or_congr_right Finset.mem_biUnion)

theorem spokes_iff : e ∈ spokes H x ↔ e ∈ H ∧ x ∈ e := Finset.mem_filter

theorem earlier_del (hs : J ⊆ I) : del H I ⊆ del H J :=
  fun _ he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
    (Finset.mem_filter.mp he).2.mono_right hs⟩

theorem spoke_survives (hi : HighSet H I) (hx : x ∈ S) (hs : S ⊆ I)
    (he : e ∈ H) (hxe : x ∈ e) : e ∈ del H (I \ S) := by
  refine Finset.mem_filter.mpr ⟨he,Finset.disjoint_left.mpr ?_⟩
  intro y hye hy
  obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
  exact hn (hi.2 _ he _ hy hye _ (hs hx) hxe ▸ hx)

theorem split_del (he : e ∈ del H (I \ S)) :
    e ∈ del H I ∨ ∃ x ∈ S, x ∈ e := by
  by_cases h : Disjoint e I
  · exact Or.inl (Finset.mem_filter.mpr ⟨del_subset _ _ he,h⟩)
  obtain ⟨x,hx,hI⟩ := Finset.not_disjoint_iff.mp h
  exact Or.inr ⟨x,Classical.byContradiction (fun hn =>
    Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hx (Finset.mem_sdiff.mpr ⟨hI,hn⟩)),hx⟩

theorem into_stage (hp : SubcubicInput) {U : Finset ℝ} (h : Critical67 U) :
    ∃ I P, Stage (apEdges U) I P := by
  classical
  obtain ⟨J,hj,_,_,P,hP,bp,hw,_⟩ := initial67 hp h
  obtain ⟨h45,h67,hv,hc,hm,ht,_⟩ := h
  let H := apEdges U
  let I := J.filter (fun x => Near H x P)
  have hi : I ⊆ J := Finset.filter_subset _ _
  have a := ap_admissible h45
  have pc := connected_component (a.ha.mono (del_subset H J)) hP
  have hcl := isClosedIn_of_mem_comps hP
  refine ⟨I,P,a,connected_of_ncomp a.ha hc,?_,(congrArg Finset.card hv).trans h67,hm,hj.1.sub hi,?_,bp,hw,
    fun _ hx => (Finset.mem_filter.mp hx).2⟩
  · unfold slack; rw [hv,h67,hm,ht]; norm_num
  apply mem_comps_of_connected_closed (a.ha.mono (del_subset H I)) pc
  refine ⟨hcl.1.trans (earlier_del hi),?_⟩
  intro e he hD
  have hh := del_subset _ _ he
  apply hcl.2 e _ hD
  refine Finset.mem_filter.mpr ⟨hh,Finset.disjoint_left.mpr ?_⟩
  intro x hx hxJ
  exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hx
    (Finset.mem_filter.mpr ⟨hxJ,show Near H x P from ⟨_,hh,hx,hD⟩⟩)

namespace Stage
variable (d : Stage H I P)
include d

theorem residual : Admissible (del H I) := d.a.sub (del_subset H I)
theorem slack_eq : slack (del H I) = 1 :=
  (deletion d.a.ha d.a.hs d.b.le d.hi).2.2.2.1.trans d.b
theorem padm : Admissible P := d.residual.sub (isClosedIn_of_mem_comps d.hp).1
theorem pconn : Connected P := connected_component d.residual.ha d.hp
theorem pcard : (verts P).card ≤ 67 :=
  (Finset.card_le_card (verts_mono ((isClosedIn_of_mem_comps d.hp).1.trans
    (del_subset H I)))).trans d.n.le

theorem tight (hc : C ∈ comps (del H I)) (hne : C ≠ P) : slack C = 0 := by
  obtain ⟨Q,hq,bq,all⟩ := one_component d.residual.ha d.residual.hs d.slack_eq
  have eq : P = Q := by
    by_contra hn
    have := all P d.hp hn
    have := d.bp
    omega
  exact all C hc (hne ∘ (·.trans eq.symm))

theorem data (tr : TightThrough 67) (hc : C ∈ comps (del H I)) (hne : C ≠ P) :
    TightData C := by
  have sub := (isClosedIn_of_mem_comps hc).1
  exact tr C (d.residual.sub sub) (connected_component d.residual.ha hc)
    (d.tight hc hne) ((Finset.card_le_card
      (verts_mono (sub.trans (del_subset H I)))).trans d.n.le)

theorem pf (hx : x ∈ I) : P ∈ fan H I x := fan_iff.mpr ⟨d.hp,d.near x hx⟩

theorem other_near (hc : C ∈ comps (del H I)) (hn : C ≠ P) :
    ∃ x ∈ I, C ∈ satellites H I P x := by
  by_contra no
  have h := isClosedIn_of_mem_comps hc
  have cl : IsClosedIn H C := by
    refine ⟨h.1.trans (del_subset _ _),?_⟩
    intro e he hD
    apply h.2 _ _ hD
    refine Finset.mem_filter.mpr ⟨he,Finset.disjoint_left.mpr ?_⟩
    exact fun x hx hxI => no ⟨x,hxI,sat_iff.mpr ⟨hn,hc,_,he,hx,hD⟩⟩
  have eq := d.c.eq_of_closed cl (nonempty_of_mem_comps hc)
  have b := d.tight hc hn
  exact zero_ne_one (α := ℤ) (b.symm.trans ((congrArg slack eq).trans d.b))

theorem star_in (hs : S ⊆ I) (hx : x ∈ S) :
    spokes H x ⊆ del H (I \ S) :=
  fun _ he => spoke_survives d.hi hx hs (spokes_iff.mp he).1 (spokes_iff.mp he).2

theorem high_partial (hs : S ⊆ I) : HighSet (del H (I \ S)) S := by
  refine ⟨?_,fun e he x hx hxe y hy hye =>
    d.hi.2 _ (del_subset _ _ he) _ (hs hx) hxe _ (hs hy) hye⟩
  intro x hx
  have eq : spokes (del H (I \ S)) x = spokes H x := by
    ext e
    rw [spokes_iff,spokes_iff]
    exact ⟨fun h => ⟨del_subset _ _ h.1,h.2⟩,
      fun h => ⟨spoke_survives d.hi hx hs h.1 h.2,h.2⟩⟩
  exact (congrArg Finset.card eq).trans (d.hi.1 x (hs hx))

theorem single (hx : x ∈ I) :
    ∃ D, Raised (del H (I \ {x})) (del H I) D x ∧ touched (del H I) D = fan H I x := by
  let K := del H (I \ {x})
  have hs : ({x} : Finset ℝ) ⊆ I := Finset.singleton_subset_iff.mpr hx
  have dx : deg K x = 4 := (d.high_partial hs).1 x (by simp)
  have b : slack K = 1 :=
    (deletion d.a.ha d.a.hs d.b.le (d.hi.sub Finset.sdiff_subset)).2.2.2.1.trans d.b
  have k := raised (d.a.sub (del_subset _ _)) b.le dx
  have heq : del K {x} = del H I := by
    ext e
    constructor
    · intro he
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp he
      rcases split_del h with ho|⟨y,hy,hye⟩
      · exact ho
      · exact (Finset.disjoint_left.mp h' hye hy).elim
    · intro he
      exact Finset.mem_filter.mpr ⟨earlier_del Finset.sdiff_subset he,
        (Finset.mem_filter.mp he).2.mono_right hs⟩
  rw [heq] at k
  refine ⟨_,k,?_⟩
  ext C
  rw [fan_iff]
  constructor
  · intro h
    obtain ⟨e,he,hm⟩ := touch_iff.mp h
    obtain ⟨p,hp,hp'⟩ := met_point hm
    exact ⟨touch_sub h,insert x e,del_subset _ _ (k.add _ he),by simp,
      Finset.not_disjoint_iff.mpr ⟨p,Finset.mem_insert_of_mem hp,hp'⟩⟩
  · rintro ⟨hc,e,he,hxe,hD⟩
    have he' := spoke_survives d.hi (show x ∈ ({x} : Finset ℝ) by simp) hs he hxe
    have hn : e ∉ del H I := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hxe hx
    obtain ⟨f,hf,rfl⟩ := k.all e he' hn
    obtain ⟨p,hp,hp'⟩ := Finset.not_disjoint_iff.mp hD
    have hpne : p ≠ x := fun h => k.fresh (h ▸ verts_mono (isClosedIn_of_mem_comps hc).1 hp')
    exact met_from_touch hf (meeting_of_mem hc ((Finset.mem_insert.mp hp).resolve_left hpne) hp')
end Stage
#print axioms into_stage
#print axioms Stage.single
end PA757.Review
