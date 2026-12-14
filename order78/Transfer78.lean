import Statement67
import Bridge757
import Close22
import ChainUpper
import Charge
/- Private order-78 transfer. Derived from the supplied Pan Arabica Systems
   trial and candidates, including the work of Ada Folio & Andre N.
   No imported project source is changed. See checks/transfer.py for provenance. -/

section
-- Probe (source body)

open E757 PA757.Review.Psi PA757.Four Erdos757EightFifteenths
namespace PA757.Review.Tables

theorem trial_prior (M : ℕ) : Prior M :=
  no_challenge.outer local_checked

theorem trial_unrestricted (H : sys) (a : Allowed H) (c : CutFree H) :
    0 ≤ val H ∧ Num.chamber (verts H).card H.card (tau H) ∧
      Num.leafBound (verts H).card H.card (tau H) (leaves H).card := by
  have he : Prior (H.card + 3) := trial_prior _
  have pos := he H a c (by omega)
  refine ⟨pos, ⟨?_, ?_⟩, he.low_leaf local_checked a c (by omega)⟩
  · rw [val_z] at pos
    omega
  intro z s
  have v := val_z H
  have := (no_challenge.inner local_checked he a c (by omega) (by omega) s).chamber
  omega

theorem trial_shape (H : sys) (a : Allowed H) (c : CutFree H)
    (v : val H ≤ 17) (s : S H < 0) : Target H :=
  no_challenge.inner local_checked (trial_prior (H.card + 3)) a c (by omega) v s

theorem trial_cut_free : PA757.Pilot.CutFreeClaim := by
  intro H a hs c
  have z := (trial_unrestricted H a c).2.1.1
  unfold Num.z at z
  have := sparse_count a.inA hs c.1
  unfold PA757.Pilot.Good73
  omega

theorem trial_sidon {F : Finset ℝ} (h : Is45 (F : Set ℝ))
    (ne : F.Nonempty) (d : Subcubic (apEdges F)) :
    ∃ S : Finset ℝ, S ⊆ F ∧ IsSidon (S : Set ℝ) ∧
      40 * F.card + 20 ≤ 73 * S.card := by
  exact PA757.Pilot.sidon_of_cut_free trial_cut_free h ne d
end PA757.Review.Tables


end

section
-- Order78 (source body)

open E757 Erdos757EightFifteenths
namespace PA757
theorem obstruction78 {F : Finset ℝ} (h : Is45 (F : Set ℝ)) (hf : F.card = 78)
    (bad : ∀ S : Finset ℝ, S ⊆ F → IsSidon (S : Set ℝ) → S.card ≤ 43) :
    verts (apEdges F) = F ∧ ncomp (apEdges F) = 1 ∧
    (apEdges F).card = 76 ∧ tau (apEdges F) = 35 ∧
    (∀ x ∈ F, deg (apEdges F) x ≤ 4 ∧ tau (del (apEdges F) {x}) = 34 ∧
      (deg (apEdges F) x = 4 → (verts (del (apEdges F) {x})).card = 77)) ∧
    (∀ K : System ℝ, K ⊂ apEdges F → tau K ≤ 34) := by
  have ha := apEdges_inA h
  have hs := apEdges_sparse h
  obtain ⟨S, hS, hsS, htS⟩ := sidon_complement h
  have hb := bad S hS hsS
  have hne : (apEdges F).Nonempty := by
    rcases (apEdges F).eq_empty_or_nonempty with h0 | hp
    · rw [h0, tau_empty] at htS
      omega
    · exact hp
  have hv := Finset.card_le_card (ap_verts_subset F)
  have hc := one_le_ncomp ha.edges_nonempty hne
  have hr := card_add_two_ncomp_le ha.1.card3 hs
  have ht := sparse_inequality ha hs
  have hvF : verts (apEdges F) = F :=
    Finset.eq_of_subset_of_card_le (ap_verts_subset F) (by omega)
  refine ⟨hvF, by omega, by omega, by omega, ?_, ?_⟩
  · intro x hx
    have hy : x ∈ verts (apEdges F) := by rwa [hvF]
    have vd := card_verts_del hy
    have ed := card_eq_card_del_add_deg (apEdges F) x
    have td := tau_le_tau_del_add_one ha.edges_nonempty x
    have sub := del_subset (apEdges F) {x}
    have sd := sparse_inequality (ha.mono sub) (sparse_subset hs sub)
    exact ⟨by omega, by omega, by intro; omega⟩
  · intro K hK
    have hn := Finset.card_lt_card hK
    have hsub : K ⊆ apEdges F := hK.1
    have hsk := sparse_inequality (ha.mono hsub) (sparse_subset hs hsub)
    have hvk : verts K ⊆ verts (apEdges F) := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨e, hsub he, hxe⟩
    have := Finset.card_le_card hvk
    omega
end PA757

namespace PA757
/-- The exact residual question is restricted to realizable systems. -/
def Critical78 (F : Finset ℝ) : Prop :=
    Is45 (F : Set ℝ) ∧ F.card = 78 ∧
    verts (apEdges F) = F ∧ ncomp (apEdges F) = 1 ∧
    (apEdges F).card = 76 ∧ tau (apEdges F) = 35 ∧
    (∀ x ∈ F, deg (apEdges F) x ≤ 4 ∧ tau (del (apEdges F) {x}) = 34 ∧
      (deg (apEdges F) x = 4 → (verts (del (apEdges F) {x})).card = 77)) ∧
    (∀ K : System ℝ, K ⊂ apEdges F → tau K ≤ 34)

/-- A two-way reduction. This theorem does not decide whether the obstruction exists. -/
theorem exact78_iff : Chain.Exact 78 44 ↔ ¬ ∃ F, Critical78 F := by
  constructor
  · rintro ⟨hlo, _⟩ ⟨F, h, hn, _, _, _, ht, _, _⟩
    obtain ⟨S, hS, hs, hc⟩ := hlo F h hn
    have hfin : S.Finite := F.finite_toSet.subset hS
    obtain ⟨T, rfl⟩ : ∃ T : Finset ℝ, (T : Set ℝ) = S := ⟨hfin.toFinset, hfin.coe_toFinset⟩
    have hu := sidon_complement_bound (Finset.coe_subset.mp hS) hs
    rw [Set.ncard_coe_finset] at hc
    omega
  · intro hno
    refine ⟨?_, Chain.upper_all 78⟩
    intro F h hf
    by_contra hbad
    apply hno
    refine ⟨F, h, hf, obstruction78 h hf ?_⟩
    intro S hS hs
    by_contra hn
    exact hbad ⟨S, Finset.coe_subset.mpr hS, hs, by rw [Set.ncard_coe_finset]; omega⟩

end PA757

end

section
-- Slice78 (source body)

open E757
namespace PA757.Review
variable {ι : Type*} [DecidableEq ι] {P : System ℝ} {A : Finset ι} {r : ι → System ℝ}

theorem charge_slice (hl : LargeInput) (a : Admissible P) (c : Connected P)
    (hb : slack P = 1) (hw : WeightBound P)
    (br : ∀ i ∈ A, Bridge P (r i)) (hr : Restored P A r)
    (b : ℤ) (eq : Num.w (verts P).card P.card + 11*b = 67)
    (enough : b ≤ (A.card : ℤ)) : False := by
  have hL := hw.1
  have low := hw.2 b eq
  have hs := sparse_count a.ha a.hs c.1
  have hn : ((verts P).card : ℤ) ≤ Num.w (verts P).card P.card := by
    unfold Num.w
    omega
  have pos : 1 ≤ b := by omega
  have can : b.toNat ≤ A.card := by omega
  obtain ⟨B, sub, sz⟩ := Finset.exists_subset_card_eq can
  have hrB : Restored P B r := fun S hS => hr S (hS.trans sub)
  have brB : ∀ i ∈ B, Bridge P (r i) := fun i hi => br i (sub hi)
  have bound := charge hl a c hb brB hrB (by omega) (by omega)
  omega

theorem finish_charges78 (hl : LargeInput) (a : Admissible P) (c : Connected P)
    (hb : slack P = 1) (hw : WeightBound P) (s u j : ℕ)
    (hn : (verts P).card + 3*s + 10*u + j = 78)
    (hm : P.card + s + 7*u + 4*j = 76)
    (hcount : s + 2*u ≤ j + A.card)
    (br : ∀ i ∈ A, Bridge P (r i)) (hr : Restored P A r) : False := by
  have h := Num.weight (np := (verts P).card) (mp := P.card) (s₀ := s)
    (u := u) (j := j) (n := 78) (m := 76) (by omega) (by omega)
  have h78 : Num.w 78 76 = 78 := by unfold Num.w; norm_num
  rw [h78] at h
  exact charge_slice hl a c hb hw br hr ((s : ℤ) + 2*u - j - 1) (by omega) (by omega)

end PA757.Review

end

section
-- NextOrders (source body)
namespace PanArabica.NextOrders
theorem small_slack (n m t : Int)
    (sparse : m + 2 ≤ n) (slack : 3*n + 2*m - 11*t ≤ 1)
    (z : 0 ≤ 18*n + 15*m + 10 - 73*t) :
    m ≤ 65 := by
  by_cases h : m ≤ 65
  · exact h
  have r : n = m + 2 := by omega
  have b : 3*n + 2*m - 11*t = 1 := by omega
  omega

end PanArabica.NextOrders

end

open E757 Erdos757EightFifteenths
namespace PA757.Review

/-- Return to the old size range before invoking either Base67 lemma.
    The uncapped inequality is applied only inside the hereditary subcubic class. -/
theorem return_to_67 {K : sys} (a : Admissible K) (c : Connected K)
    (b : slack K ≤ 1) (d : Subcubic K) : (verts K).card ≤ 67 := by
  have al := Allowed.of_connected a.ha d (noncubic_of_sparse a.ha a.hs c.1) c
  have cf := cut_free a.ha a.hs b c
  have z := (Tables.trial_unrestricted K al cf).2.1.1
  have sp := sparse_count a.ha a.hs c.1
  have eq := (Num.identities (verts K).card K.card (tau K)).1
  change Num.b (verts K).card K.card (tau K) ≤ 1 at b
  have cap := PanArabica.NextOrders.small_slack (verts K).card K.card (tau K)
    (by omega) b z
  by_cases r : (verts K).card = K.card + 2
  · omega
  omega

/-- A realizable obstruction really has degree four somewhere. -/
theorem degree_four78 {F : Finset ℝ} (h : Critical78 F) :
    ∃ x ∈ F, deg (apEdges F) x = 4 := by
  obtain ⟨h45,hn,hv,hc,hm,ht,_,_⟩ := h
  have a := ap_admissible h45
  have c := connected_of_ncomp a.ha hc
  have b : slack (apEdges F) = 1 := by unfold slack; rw [hv,hn,hm,ht]; norm_num
  have nd : ¬ Subcubic (apEdges F) := by
    intro d
    have bound := return_to_67 a c b.le d
    rw [hv,hn] at bound
    omega
  obtain ⟨x,dx⟩ := high_of_not_subcubic a b.le nd
  refine ⟨x,?_,dx⟩
  rw [← hv]
  exact mem_verts_of_deg_pos (by omega)

theorem simultaneous78 {F : Finset ℝ} (h : Critical78 F) :
    ∃ I, FullHigh (apEdges F) I ∧ Subcubic (del (apEdges F) I) ∧
    ∀ J ⊆ I,
      J.card ≤ 19 ∧ (del (apEdges F) J).Nonempty ∧
      (verts (del (apEdges F) J)).card + J.card = 78 ∧
      (del (apEdges F) J).card + 4 * J.card = 76 ∧
      tau (del (apEdges F) J) + J.card = 35 ∧
      slack (del (apEdges F) J) = 1 ∧
      isolates (apEdges F) J = ∅ ∧
      ∃ P ∈ comps (del (apEdges F) J), slack P = 1 ∧
        ∀ Q ∈ comps (del (apEdges F) J), Q ≠ P → slack Q = 0 := by
  obtain ⟨h45,hN,hV,_,hM,hT,dg,_⟩ := h
  have ha := apEdges_inA h45
  have hs := apEdges_sparse h45
  have hb : slack (apEdges F) = 1 := by
    unfold slack
    rw [hV,hN,hM,hT]
    norm_num
  have cap : ∀ x ∈ verts (apEdges F), deg (apEdges F) x ≤ 4 := by
    rw [hV]
    exact fun x hx => (dg x hx).1
  obtain ⟨I,hI⟩ := full_exists (apEdges F)
  refine ⟨I,hI,full_subcubic cap hI,?_⟩
  intro J hJ
  obtain ⟨v,m,t,b,s⟩ := deletion ha hs hb.le (hI.1.sub hJ)
  rw [hV,hN] at v
  rw [hM] at m
  rw [hT] at t
  rw [hb] at b
  have sub := del_subset (apEdges F) J
  have remain : 16 ≤ tau (del (apEdges F) J) := by omega
  have ne : (del (apEdges F) J).Nonempty := by
    rcases (del (apEdges F) J).eq_empty_or_nonempty with h0|hp
    · rw [h0, tau_empty] at remain
      omega
    exact hp
  refine ⟨by omega,ne,v,m,t,b,s,?_⟩
  exact one_component (ha.mono sub) (sparse_subset hs sub) b

theorem initial78 (hp : SubcubicInput) {F : Finset ℝ} (h : Critical78 F) :
    ∃ I, FullHigh (apEdges F) I ∧ I.Nonempty ∧
      Subcubic (del (apEdges F) I) ∧
      ∃ P ∈ comps (del (apEdges F) I), slack P = 1 ∧ WeightBound P ∧
        ∀ Q ∈ comps (del (apEdges F) I), Q ≠ P → slack Q = 0 := by
  obtain ⟨I,hi,hd,all⟩ := simultaneous78 h
  obtain ⟨_,_,_,_,_,_,_,P,hp',bp,rest⟩ := all I (Finset.Subset.refl _)
  have a := (ap_admissible h.1).sub (del_subset (apEdges F) I)
  have sub := (isClosedIn_of_mem_comps hp').1
  have pc := connected_component a.ha hp'
  have pd : Subcubic P := fun x => (deg_mono sub x).trans (hd x)
  have w := subcubic_positive hp (a.sub sub) pc bp pd
    (return_to_67 (a.sub sub) pc bp.le pd)
  refine ⟨I,hi,?_,hd,P,hp',bp,w,rest⟩
  by_contra! he
  simp [he,del] at hd
  obtain ⟨x,_,dx⟩ := degree_four78 h
  have := hd x
  omega

theorem tight_through78 (hp : SubcubicInput) (h21 : No21Input) (sm : SmallInput)
    (n : ℕ) (hn : n ≤ 78) : TightThrough n := by
  induction n with
  | zero =>
    intro H a c b hv
    have := sparse_count a.ha a.hs c.1
    exfalso
    omega
  | succ n ih =>
    intro H a c b hv
    by_cases d : Subcubic H
    · exact subcubic_tight hp h21 a c b d (return_to_67 a c (by omega) d)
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

theorem restrict_tight78 (tr : TightThrough 78) : TightThrough 67 :=
  fun K a c b h => tr K a c b (by omega)

end PA757.Review

-- From Stage.lean
namespace PA757.Review
variable {H P C F : sys} {I J S : Finset ℝ} {x y : ℝ} {e : link}

structure Stage78 (H : sys) (I : Finset ℝ) (P : sys) : Prop where
  a : Admissible H
  c : Connected H
  b : slack H = 1
  n : (verts H).card = 78
  m : H.card = 76
  hi : HighSet H I
  hp : P ∈ comps (del H I)
  bp : slack P = 1
  hw : WeightBound P
  near : ∀ x ∈ I, Near H x P

theorem into_stage78 (hp : SubcubicInput) {U : Finset ℝ} (h : Critical78 U) :
    ∃ I P, Stage78 (apEdges U) I P := by
  classical
  obtain ⟨J,hj,_,_,P,hP,bp,hw,_⟩ := initial78 hp h
  obtain ⟨h45,h78,hv,hc,hm,ht,_⟩ := h
  let H := apEdges U
  let I := J.filter (fun x => Near H x P)
  have hi : I ⊆ J := Finset.filter_subset _ _
  have a := ap_admissible h45
  have pc := connected_component (a.ha.mono (del_subset H J)) hP
  have hcl := isClosedIn_of_mem_comps hP
  refine ⟨I,P,a,connected_of_ncomp a.ha hc,?_,(congrArg Finset.card hv).trans h78,hm,hj.1.sub hi,?_,bp,hw,
    fun _ hx => (Finset.mem_filter.mp hx).2⟩
  · unfold slack; rw [hv,h78,hm,ht]; norm_num
  apply mem_comps_of_connected_closed (a.ha.mono (del_subset H I)) pc
  refine ⟨hcl.1.trans (earlier_del hi),?_⟩
  intro e he hD
  have hh := del_subset _ _ he
  apply hcl.2 e _ hD
  refine Finset.mem_filter.mpr ⟨hh,Finset.disjoint_left.mpr ?_⟩
  intro x hx hxJ
  exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hx
    (Finset.mem_filter.mpr ⟨hxJ,show Near H x P from ⟨_,hh,hx,hD⟩⟩)

namespace Stage78
variable (d : Stage78 H I P)
include d

theorem residual : Admissible (del H I) := d.a.sub (del_subset H I)
theorem slack_eq : slack (del H I) = 1 :=
  (deletion d.a.ha d.a.hs d.b.le d.hi).2.2.2.1.trans d.b
theorem padm : Admissible P := d.residual.sub (isClosedIn_of_mem_comps d.hp).1
theorem pconn : Connected P := connected_component d.residual.ha d.hp
theorem pcard : (verts P).card ≤ 56 := by
  have sp := sparse_count d.padm.ha d.padm.hs d.pconn.1
  have hw := d.hw.1
  unfold Num.w at hw
  omega

theorem tight (hc : C ∈ comps (del H I)) (hne : C ≠ P) : slack C = 0 := by
  obtain ⟨Q,hq,bq,all⟩ := one_component d.residual.ha d.residual.hs d.slack_eq
  have eq : P = Q := by
    by_contra hn
    have := all P d.hp hn
    have := d.bp
    omega
  exact all C hc (hne ∘ (·.trans eq.symm))

theorem data (tr : TightThrough 78) (hc : C ∈ comps (del H I)) (hne : C ≠ P) :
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
end Stage78
end PA757.Review

-- From Merge.lean
namespace PA757.Review
variable {H P C F K : sys} {I J S : Finset ℝ} {x y : ℝ} {e : link}

namespace Stage78
variable (d : Stage78 H I P)
include d

theorem piece_sub : pieces H I P S ⊆ comps (del H I) := by
  intro C hc
  rcases pieces_iff.mp hc with rfl|⟨x,_,hC⟩
  · exact d.hp
  exact (sat_iff.mp hC).2.1

theorem piece_old (hc : C ∈ pieces H I P S) : C ⊆ del H I :=
  (isClosedIn_of_mem_comps (d.piece_sub hc)).1

theorem zone_sub (hs : S ⊆ I) : zone H I P S ⊆ del H (I \ S) := by
  intro e he
  rcases zone_iff.mp he with ⟨C,hC,h⟩|⟨x,hx,h⟩
  · exact earlier_del Finset.sdiff_subset (d.piece_old hC h)
  exact d.star_in hs hx h

theorem zone_closed (hs : S ⊆ I) : IsClosedIn (del H (I \ S)) (zone H I P S) := by
  refine ⟨d.zone_sub hs,?_⟩
  intro e he hd
  rcases split_del he with old|⟨x,hx,hxe⟩
  · obtain ⟨C,hC,heC⟩ := component_of_edge d.residual.ha old
    obtain ⟨y,hye,hy⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨f,hf,hyf⟩ := in_verts_iff.mp hy
    rcases zone_iff.mp hf with ⟨B,hB,hfB⟩|⟨x,hx,hf'⟩
    · exact zone_part hB ((isClosedIn_of_mem_comps (d.piece_sub hB)).2 e old
        (Finset.not_disjoint_iff.mpr ⟨_,hye,mem_verts_of_mem hfB hyf⟩))
    obtain ⟨hfH,hxf⟩ := spokes_iff.mp hf'
    exact zone_part (fan_piece hx (fan_iff.mpr ⟨hC,f,hfH,hxf,
      Finset.not_disjoint_iff.mpr ⟨_,hyf,mem_verts_of_mem heC hye⟩⟩)) heC
  exact zone_spoke hx (spokes_iff.mpr ⟨del_subset _ _ he,hxe⟩)

theorem zone_mem (hs : S ⊆ I) : zone H I P S ∈ comps (del H (I \ S)) := by
  let R := del H (I \ S)
  have a : InA R := d.a.ha.mono (del_subset _ _)
  have sub : P ⊆ R := zone_start.trans (d.zone_sub hs)
  obtain ⟨e,he⟩ := d.pconn.1
  obtain ⟨p,hpe⟩ := d.padm.ha.edges_nonempty e he
  have hp := mem_verts_of_mem he hpe
  have hpR := verts_mono sub hp
  let K := compOf R p
  have km : K ∈ comps R := mem_comps.mpr ⟨p,hpR,rfl⟩
  have cl := isClosedIn_of_mem_comps km
  have hpK : p ∈ verts K := mem_verts_compOf hpR
  have ps := d.pconn.sub_of_closed a sub cl hp hpK
  have sp : ∀ x ∈ S, spokes H x ⊆ K := by
    intro x hx f hf
    obtain ⟨g,hg,hxg,hn⟩ := d.near _ (hs hx)
    obtain ⟨q,hq,hqP⟩ := Finset.not_disjoint_iff.mp hn
    have gK := cl.2 g (d.star_in hs hx (spokes_iff.mpr ⟨hg,hxg⟩))
      (Finset.not_disjoint_iff.mpr ⟨q,hq,verts_mono ps hqP⟩)
    exact cl.2 f (d.star_in hs hx hf) (Finset.not_disjoint_iff.mpr
      ⟨x,(spokes_iff.mp hf).2,mem_verts_of_mem gK hxg⟩)
  have eq : zone H I P S = K := by
    apply Finset.Subset.antisymm _
      ((connected_component a km).sub_of_closed a cl.1 (d.zone_closed hs)
        hpK (verts_mono zone_start hp))
    intro f hf
    rcases zone_iff.mp hf with ⟨C,hC,hfC⟩|⟨x,hx,hf'⟩
    · have cc := connected_component d.residual.ha (d.piece_sub hC)
      have subC := (zone_part hC).trans (d.zone_sub hs)
      rcases pieces_iff.mp hC with rfl|⟨x,hx,hxC⟩
      · exact ps hfC
      obtain ⟨_,_,g,hg,hxg,hgC⟩ := sat_iff.mp hxC
      obtain ⟨q,hq,hqC⟩ := Finset.not_disjoint_iff.mp hgC
      have hqK := mem_verts_of_mem (sp _ hx (spokes_iff.mpr ⟨hg,hxg⟩)) hq
      exact cc.sub_of_closed a subC cl hqC hqK hfC
    exact sp _ hx hf'
  rw [eq]
  exact km

theorem zone_comps (hs : S ⊆ I) :
    comps (del (zone H I P S) S) = pieces H I P S := by
  have eq : del (zone H I P S) S = (pieces H I P S).biUnion id := by
    ext e
    constructor
    · intro he
      obtain ⟨he',hd⟩ := Finset.mem_filter.mp he
      rcases zone_iff.mp he' with he''|⟨x,hx,h⟩
      · exact Finset.mem_biUnion.mpr he''
      exact (Finset.disjoint_left.mp hd (spokes_iff.mp h).2 hx).elim
    · intro he
      obtain ⟨C,hC,h⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_filter.mpr ⟨zone_part hC h,
        (Finset.mem_filter.mp (d.piece_old hC h)).2.mono_right hs⟩
  rw [eq]
  exact comps_merged d.residual.ha d.piece_sub

theorem zone_adm (hs : S ⊆ I) : Admissible (zone H I P S) :=
  d.a.sub ((d.zone_sub hs).trans (del_subset H _))

theorem zone_conn (hs : S ⊆ I) : Connected (zone H I P S) :=
  connected_component (d.a.ha.mono (del_subset _ _)) (d.zone_mem hs)

theorem zone_high (hs : S ⊆ I) : HighSet (zone H I P S) S := by
  have hi := d.high_partial hs
  refine ⟨?_,fun e he => hi.2 _ (d.zone_sub hs he)⟩
  intro x hx
  obtain ⟨e,he,hxe,_⟩ := d.near x (hs hx)
  exact (component_deg (d.zone_mem hs)
    (mem_verts_of_mem (zone_spoke hx (spokes_iff.mpr ⟨he,hxe⟩)) hxe)).trans (hi.1 x hx)

theorem zone_small (hs : S ⊆ I) : slack (zone H I P S) ≤ 1 := by
  have a := d.a.sub (del_subset H (I \ S))
  have b := (deletion d.a.ha d.a.hs d.b.le
    (d.hi.sub (show I \ S ⊆ I from Finset.sdiff_subset))).2.2.2.1.trans d.b
  exact (component_slack a (d.zone_mem hs)).trans b.le

theorem zone_numbers (hs : S ⊆ I) :
    slack (zone H I P S) = 1 ∧
    (verts (zone H I P S)).card = (∑ C ∈ pieces H I P S, (verts C).card) + S.card ∧
    (zone H I P S).card = (∑ C ∈ pieces H I P S, C.card) + 4*S.card ∧
    tau (zone H I P S) = (∑ C ∈ pieces H I P S, tau C) + S.card := by
  have a := d.zone_adm hs
  obtain ⟨hn,hm,ht,hb,_⟩ := deletion a.ha a.hs (d.zone_small hs) (d.zone_high hs)
  have af := a.sub (del_subset _ S)
  have bp : P ∈ comps (del (zone H I P S) S) := by rw [d.zone_comps hs]; exact Finset.mem_insert_self _ _
  have h := component_slack af bp
  rw [d.bp,hb] at h
  rw [← sum_card_verts_comps af.ha.edges_nonempty,d.zone_comps hs] at hn
  rw [← sum_card_comps af.ha.edges_nonempty,d.zone_comps hs] at hm
  rw [tau_eq_sum_comps af.ha.edges_nonempty,d.zone_comps hs] at ht
  exact ⟨le_antisymm (d.zone_small hs) h,hn.symm,hm.symm,ht.symm⟩
end Stage78
end PA757.Review

-- From Next.lean
namespace PA757.Review
variable {H F P D C : sys} {I : Finset ℝ} {x : ℝ}

theorem Stage78.after_eight (d : Stage78 H I P) (sm : SmallInput) (tr : TightThrough 78)
    (n : (verts P).card = 8) : ∃ J Q, Stage78 H J Q ∧ (verts Q).card ≠ 8 := by
  have hI : I.Nonempty := by
    by_contra! h
    have hP := d.hp
    rw [h] at hP
    have he : del H ∅ = H := by simp [del]
    rw [he,comps_eq_singleton d.c d.a.ha,Finset.mem_singleton] at hP
    rw [hP,d.n] at n
    contradiction
  obtain ⟨x,hx⟩ := hI
  let S : Finset ℝ := {x}
  let Q := zone H I P S
  have hs : S ⊆ I := Finset.singleton_subset_iff.mpr hx
  have dx : deg Q x = 4 := (d.zone_high hs).1 x (by simp [S])
  have b : slack Q = 1 := (d.zone_numbers hs).1
  have k := raised (d.zone_adm hs) b.le dx
  have eq := Finset.Subset.antisymm (touch_sub (D:=linkDemands Q (del Q {x})))
    (connected_meeting_links (d.zone_conn hs) (del_strict (mem_verts_of_deg_pos (by omega))))
  have ce : comps (del Q {x}) = pieces H I P S := d.zone_comps hs
  have hp : P ∈ comps (del Q {x}) := by rw [ce]; exact Finset.mem_insert_self _ _
  have ht : ∀ A ∈ comps (del Q {x}), A ≠ P → slack A = 0 ∧ TightData A := by
    intro A hA ne
    have ha := d.piece_sub (ce ▸ hA)
    exact ⟨d.tight ha ne,d.data tr ha ne⟩
  obtain ⟨hw,ne⟩ := k.eight_next sm (d.zone_conn hs) dx eq hp d.bp n ht
  refine ⟨I \ S,Q,⟨d.a,d.c,d.b,d.n,d.m,d.hi.sub Finset.sdiff_subset,d.zone_mem hs,b,hw,?_⟩,ne⟩
  intro y hy
  obtain ⟨e,he,hye,hn⟩ := d.near y (Finset.mem_sdiff.mp hy).1
  exact ⟨e,he,hye,fun h => hn (h.mono_right (verts_mono zone_start))⟩

theorem ready_stage78 (hp : SubcubicInput) (sm : SmallInput) (tr : TightThrough 78)
    {U : Finset ℝ} (h : Critical78 U) :
    ∃ I P, Stage78 (apEdges U) I P ∧ (verts P).card ≠ 8 := by
  obtain ⟨I,P,d⟩ := into_stage78 hp h
  by_cases n : (verts P).card = 8
  · exact d.after_eight sm tr n
  exact ⟨I,P,d,n⟩

end PA757.Review

-- From Satellite.lean
namespace PA757.Review
variable {H F D P A B C : sys} {I : Finset ℝ} {x : ℝ} {e f g h : link}

namespace Stage78
variable (d : Stage78 H I P)
include d

theorem two_bound (hx : x ∈ I) : (satellites H I P x).card ≤ 2 := by
  obtain ⟨D,k,eq⟩ := d.single hx
  have h := k.s.size_le
  rw [eq] at h
  have := Finset.card_erase_add_one (d.pf hx)
  unfold satellites
  omega

theorem tools_of_other (tr : TightThrough 78) (np : (verts P).card ≠ 8)
    (_hc : C ∈ comps (del H I)) (_ne : C ≠ P)
    (_eq : touched (del H I) D = fan H I x) : Tools (del H I) D := by
  intro A ha
  have ha' := touch_sub ha
  by_cases heq : A = P
  · subst A
    exact tool_positive (leaf_input (restrict_tight78 tr)) d.padm d.pconn d.bp
      (d.pcard.trans (by decide)) np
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

theorem satellite (sm : SmallInput) (tr : TightThrough 78) (np : (verts P).card ≠ 8)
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

end Stage78
end PA757.Review

-- From Bridges.lean
namespace PA757.Review
variable {H F D P A B C : sys} {I : Finset ℝ} {x p : ℝ} {e f g h : link}

namespace Stage78
variable (d : Stage78 H I P)
include d

theorem spoke_new (hx : x ∈ I) (he : e ∈ spokes H x) : e ∉ P := by
  intro h
  exact Finset.disjoint_left.mp (Finset.mem_filter.mp ((isClosedIn_of_mem_comps d.hp).1 h)).2
    (spokes_iff.mp he).2 hx

omit d in
theorem add_spoke (k : Raised (del H (I \ {x})) (del H I) D x) (he : e ∈ D) :
    insert x e ∈ spokes H x :=
  spokes_iff.mpr ⟨del_subset _ _ (k.add _ he),Finset.mem_insert_self _ _⟩

theorem completion (hx : x ∈ I) (k : Raised (del H (I \ {x})) (del H I) D x)
    (ht : Tools (del H I) D) (hp : P ∈ touched (del H I) D)
    (h3 : (touched (del H I) D).card = 3)
    (eq : touched (del H I) D = fan H I x)
    (hab : satellites H I P x = {A,B}) (ne : A ≠ B) :
    Bridge P (extension H I P x) := by
  let F := del H I
  have es : (touched F D).erase P = {A,B} := by rw [eq]; exact hab
  obtain ⟨h2,hs⟩ := k.s.trio ht hp d.bp h3
  have ca := hs A (by rw [es]; simp)
  have cb := hs B (by rw [es]; simp)
  have hc := Finset.card_sdiff_add_card_eq_card (seen_sub (F:=F) (D:=D) (C:=P))
  have hd := k.s.card
  obtain ⟨g,h,_,hgh⟩ := Finset.card_eq_two.mp (show (D \ seen F D P).card = 2 by
    change (D \ seen (del H I) D P).card = 2
    dsimp only [F] at hc
    omega)
  have ga := (k.s.cross_satellites ht h3 es ne (show g ∈ D \ seen F D P by rw [hgh]; simp)).1
  have hb := (k.s.cross_satellites ht h3 es ne (show h ∈ D \ seen F D P by rw [hgh]; simp)).2
  obtain ⟨a,ha,ha'⟩ := met_point ga
  obtain ⟨b,hb,hb'⟩ := met_point hb
  obtain ⟨e,f,_,hef⟩ := Finset.card_eq_two.mp h2
  obtain ⟨he,heP⟩ := seen_iff.mp (show e ∈ seen F D P by rw [hef]; simp)
  obtain ⟨hf,hfP⟩ := seen_iff.mp (show f ∈ seen F D P by rw [hef]; simp)
  obtain ⟨p,hp,hp'⟩ := met_point heP
  obtain ⟨q,hq,hq'⟩ := met_point hfP
  have se := add_spoke k he
  have sf := add_spoke k hf
  refine ⟨p,hp',q,hq',⟨_,Finset.mem_union_left _ se,d.spoke_new hx se,
      Finset.mem_insert_of_mem hp⟩,⟨_,Finset.mem_union_left _ sf,d.spoke_new hx sf,
      Finset.mem_insert_of_mem hq⟩,?_⟩
  intro T hpt hqt
  refine ⟨{a,b},?_,?_⟩
  · have := Finset.card_insert_le a ({b} : Finset ℝ)
    simpa using this
  intro E hE
  rcases Finset.mem_union.mp hE with hE|hE
  · obtain ⟨hE,hxE⟩ := spokes_iff.mp hE
    have hs : ({x} : Finset ℝ) ⊆ I := Finset.singleton_subset_iff.mpr hx
    have hh := spoke_survives d.hi (Finset.mem_singleton_self x) hs hE hxE
    have hn : E ∉ del H I := fun h' => Finset.disjoint_left.mp (Finset.mem_filter.mp h').2 hxE hx
    obtain ⟨L,hL,rfl⟩ := k.all _ hh hn
    by_cases hL' : L ∈ seen F D P
    · rw [hef] at hL'
      simp only [Finset.mem_insert,Finset.mem_singleton] at hL'
      rcases hL' with rfl|rfl
      · exact ⟨p,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hp,Finset.mem_union_right _ hpt⟩⟩
      · exact ⟨q,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hq,Finset.mem_union_right _ hqt⟩⟩
    have hL'' : L ∈ D \ seen F D P := Finset.mem_sdiff.mpr ⟨hL,hL'⟩
    rw [hgh] at hL''
    simp only [Finset.mem_insert,Finset.mem_singleton] at hL''
    rcases hL'' with rfl|rfl
    · exact ⟨a,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem ha,by simp⟩⟩
    · exact ⟨b,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hb,by simp⟩⟩
  · obtain ⟨C,hC,hEC⟩ := Finset.mem_biUnion.mp hE
    rw [hab] at hC
    simp only [Finset.mem_insert,Finset.mem_singleton] at hC
    rcases hC with rfl|rfl
    · exact ⟨a,Finset.mem_inter.mpr ⟨single_contains ca ha' hEC,by simp⟩⟩
    · exact ⟨b,Finset.mem_inter.mpr ⟨single_contains cb hb' hEC,by simp⟩⟩

theorem bridge (tr : TightThrough 78) (np : (verts P).card ≠ 8) (hx : x ∈ I)
    (hc : (satellites H I P x).card = 2) : Bridge P (extension H I P x) := by
  obtain ⟨A,B,ne,eq⟩ := Finset.card_eq_two.mp hc
  have ha : A ∈ satellites H I P x := by rw [eq]; simp
  obtain ⟨hne,hA,_⟩ := sat_iff.mp ha
  obtain ⟨D,k,h⟩ := d.single hx
  have hp := d.pf hx
  have h3 : (touched (del H I) D).card = 3 := by
    rw [h,← Finset.card_erase_add_one hp]
    change (satellites H I P x).card + 1 = 3
    omega
  exact d.completion hx k (d.tools_of_other tr np hA hne h) (by rw [h]; exact hp)
    h3 h eq ne
end Stage78
end PA757.Review

-- From Counting.lean
namespace PA757.Review
variable {H P C : sys} {I A : Finset ℝ} {x : ℝ} {S U : Finset sys}

namespace Stage78
variable (d : Stage78 H I P)
include d

theorem centre_ne (hc : C ∈ others H I P) : (centres H I C).Nonempty := by
  obtain ⟨hne,hc⟩ := Finset.mem_erase.mp hc
  obtain ⟨x,hx,h⟩ := d.other_near hc hne
  exact ⟨x,centres_iff.mpr ⟨hx,(sat_iff.mp h).2.2⟩⟩

theorem two_centres (hc : C ∈ comps (del H I)) (n : (verts C).card = 10) (m : C.card = 7)
    (hx : x ∈ centres H I C) (cross : (crossings H C x).card ≤ 2) :
    2 ≤ (centres H I C).card := by
  by_contra! h
  let G := H \ (C ∪ crossings H C x)
  have hs : G ⊆ H := Finset.sdiff_subset
  have ac := (isClosedIn_of_mem_comps hc).1.trans (del_subset H I)
  have hdis : Disjoint (verts G) (verts C) := by
    apply Finset.disjoint_left.mpr
    intro p hp hpc
    obtain ⟨e,he,hpe⟩ := in_verts_iff.mp hp
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    have hd := Finset.not_disjoint_iff.mpr ⟨p,hpe,hpc⟩
    by_cases heI : Disjoint e I
    · exact hn (Finset.mem_union_left _ ((isClosedIn_of_mem_comps hc).2 e
        (Finset.mem_filter.mpr ⟨he,heI⟩) hd))
    obtain ⟨y,hye,hy⟩ := Finset.not_disjoint_iff.mp heI
    have hy' : y ∈ centres H I C := centres_iff.mpr ⟨hy,e,he,hye,hd⟩
    have eyx := Finset.card_le_one.mp (show (centres H I C).card ≤ 1 by omega) y hy' x hx
    exact hn (Finset.mem_union_right _ (crossings_iff.mpr ⟨he,eyx ▸ hye,hd⟩))
  have hcount := Finset.card_le_card (Finset.union_subset (verts_mono hs) (verts_mono ac))
  rw [Finset.card_union_of_disjoint hdis,d.n,n] at hcount
  have hm : H.card ≤ G.card + (C ∪ crossings H C x).card := by
    have h := Finset.card_sdiff_add_card_inter H (C ∪ crossings H C x)
    have := Finset.card_le_card (show H ∩ (C ∪ crossings H C x) ⊆ C ∪ crossings H C x from
      Finset.inter_subset_right)
    unfold G
    omega
  have := Finset.card_union_le C (crossings H C x)
  have := d.m
  have a := d.a.sub hs
  have := sparse_count a.ha a.hs (Finset.card_pos.mp (by omega))
  omega

theorem divide (sm : SmallInput) (tr : TightThrough 78) (np : (verts P).card ≠ 8) :
    ∃ S U, Division H I P S U := by
  let W := others H I P
  let S := W.filter (fun C => C.card = 1)
  have sb : S ⊆ W := Finset.filter_subset _ _
  have get : ∀ C ∈ W \ S, ∀ x ∈ centres H I C, (verts C).card = 10 ∧ C.card = 7 ∧
      satellites H I P x = {C} ∧ (crossings H C x).card ≤ 2 := by
    intro C hC x hx
    obtain ⟨hc,hn⟩ := Finset.mem_sdiff.mp hC
    exact (d.satellite sm tr np (centres_iff.mp hx).1 (sat_of_centre hc hx)).resolve_left
      (fun h => hn (Finset.mem_filter.mpr ⟨hc,h.2⟩))
  refine ⟨S,W \ S,?_,Finset.disjoint_sdiff,?_,?_,fun C hC x hx => (get C hC x hx).2.2.1⟩
  · rw [Finset.union_comm,Finset.sdiff_union_of_subset sb]
  · intro C hC
    obtain ⟨hc,m⟩ := Finset.mem_filter.mp hC
    obtain ⟨ne,hc⟩ := Finset.mem_erase.mp hc
    have n := vertices_of_one (d.residual.sub (isClosedIn_of_mem_comps hc).1).ha m
    have b := d.tight hc ne
    unfold slack at b
    exact ⟨n,m,by omega⟩
  intro C hC
  have hc := (Finset.mem_sdiff.mp hC).1
  obtain ⟨x,hx⟩ := d.centre_ne hc
  obtain ⟨n,m,_,cross⟩ := get C hC x hx
  exact ⟨n,m,d.two_centres (Finset.mem_erase.mp hc).2 n m hx cross⟩

theorem totals (v : Division H I P S U) :
    (verts P).card + 3*S.card + 10*U.card + I.card = 78 ∧
    P.card + S.card + 7*U.card + 4*I.card = 76 := by
  obtain ⟨hv,hm,_⟩ := deletion d.a.ha d.a.hs d.b.le d.hi
  have hcp : (comps (del H I)).erase P = S ∪ U := v.eq
  have ns := Finset.sum_erase_add (comps (del H I)) (fun C => (verts C).card) d.hp
  have ms := Finset.sum_erase_add (comps (del H I)) Finset.card d.hp
  rw [hcp,Finset.sum_union v.dis,Finset.sum_congr rfl (show ∀ C ∈ S, (verts C).card = 3
    from fun C h => (v.one C h).1),Finset.sum_congr rfl (show ∀ C ∈ U, (verts C).card = 10
    from fun C h => (v.ten C h).1),Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,
    sum_card_verts_comps d.residual.ha.edges_nonempty] at ns
  rw [hcp,Finset.sum_union v.dis,Finset.sum_congr rfl (show ∀ C ∈ S, C.card = 1
    from fun C h => (v.one C h).2.1),Finset.sum_congr rfl (show ∀ C ∈ U, C.card = 7
    from fun C h => (v.ten C h).2.1),Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,
    sum_card_comps d.residual.ha.edges_nonempty] at ms
  rw [d.n] at hv
  rw [d.m] at hm
  omega

theorem allocate (v : Division H I P S U) :
    ∃ A ⊆ I, S.card + 2*U.card ≤ I.card + A.card ∧
      (∀ x ∈ A, (satellites H I P x).card = 2 ∧ satellites H I P x ⊆ S) ∧
      (↑A : Set ℝ).PairwiseDisjoint (satellites H I P) := by
  classical
  have get : ∀ C ∈ S, ∃ x ∈ I, C ∈ satellites H I P x := by
    intro C hc
    have h : C ∈ others H I P := by rw [v.eq]; exact Finset.mem_union_left _ hc
    obtain ⟨ne,hc⟩ := Finset.mem_erase.mp h
    exact d.other_near hc ne
  choose! f hf hf' using get
  let T := U.biUnion (centres H I)
  have dis : (↑U : Set sys).PairwiseDisjoint (centres H I) := by
    intro C hC B hB ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have := (v.only _ hC x hx).symm.trans (v.only _ hB x hy)
    exact ne (Finset.singleton_inj.mp this)
  have sub : T ⊆ I := by
    intro x hx
    obtain ⟨_,_,hx⟩ := Finset.mem_biUnion.mp hx
    exact (centres_iff.mp hx).1
  have lo : 2*U.card ≤ T.card := by
    have h : (∑ _ ∈ U, (2:ℕ)) ≤ ∑ C ∈ U, (centres H I C).card :=
      Finset.sum_le_sum fun _ h => (v.ten _ h).2.2
    unfold T
    rw [Finset.card_biUnion dis]
    rw [Finset.sum_const,smul_eq_mul,mul_comm] at h
    exact h
  have inc : ∀ x, S.filter (fun C => f C = x) ⊆ satellites H I P x := by
    intro x C hc
    obtain ⟨hcS,rfl⟩ := Finset.mem_filter.mp hc
    exact hf' C hcS
  have zero : ∀ x ∈ T, assigned S f x = 0 := by
    intro x hx
    obtain ⟨C,hC,hx⟩ := Finset.mem_biUnion.mp hx
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro B hB
    have := inc x hB
    rw [v.only _ hC x hx,Finset.mem_singleton] at this
    exact Finset.disjoint_left.mp v.dis (Finset.mem_filter.mp hB).1 (this.symm ▸ hC)
  have two : ∀ x ∈ I, assigned S f x ≤ 2 :=
    fun x hx => (Finset.card_le_card (inc x)).trans (d.two_bound hx)
  have cnt := count_assignments I T S f (fun C hc => hf C hc) sub zero two
  let A := I.filter (fun x => assigned S f x = 2)
  have exactsat : ∀ x ∈ A, satellites H I P x = S.filter (fun C => f C = x) := by
    intro x hx
    obtain ⟨hx,eq⟩ := Finset.mem_filter.mp hx
    exact (Finset.eq_of_subset_of_card_le (inc x) ((d.two_bound hx).trans eq.ge)).symm
  refine ⟨A,Finset.filter_subset _ _,?_,?_,?_⟩
  · change S.card + T.card ≤ I.card + A.card at cnt
    omega
  · intro x hx
    rw [exactsat x hx]
    exact ⟨(Finset.mem_filter.mp hx).2,Finset.filter_subset _ _⟩
  intro x hx y hy ne
  apply Finset.disjoint_left.mpr
  intro C hC hC'
  rw [exactsat _ hx] at hC
  rw [exactsat _ hy] at hC'
  exact ne ((Finset.mem_filter.mp hC).2.symm.trans (Finset.mem_filter.mp hC').2)
end Stage78
end PA757.Review

-- From Conclude.lean
namespace PA757.Review
variable {H P : sys} {I A : Finset ℝ} {S U : Finset sys}

theorem Stage78.restored (d : Stage78 H I P) (v : Division H I P S U) (sub : A ⊆ I)
    (h2 : ∀ x ∈ A, (satellites H I P x).card = 2 ∧ satellites H I P x ⊆ S)
    (dis : (↑A : Set ℝ).PairwiseDisjoint (satellites H I P)) :
    Restored P A (extension H I P) := by
  intro J hj
  have ji := hj.trans sub
  obtain ⟨b,n,_,t⟩ := d.zone_numbers ji
  refine ⟨d.zone_adm ji,d.zone_conn ji,b,?_⟩
  let W := J.biUnion (satellites H I P)
  have ws : W ⊆ S := Finset.biUnion_subset_iff_forall_subset.mpr fun x hx => (h2 x (hj hx)).2
  have hd : (↑J : Set ℝ).PairwiseDisjoint (satellites H I P) :=
    fun _ hx _ hy hne => dis (hj hx) (hj hy) hne
  have hw : W.card = J.card*2 := by
    unfold W
    rw [Finset.card_biUnion hd,Finset.sum_congr rfl (show ∀ x ∈ J, (satellites H I P x).card = 2
      from fun x hx => (h2 x (hj hx)).1),Finset.sum_const,smul_eq_mul]
  have hp : P ∉ W := by
    intro h
    obtain ⟨x,_,h⟩ := Finset.mem_biUnion.mp h
    exact (sat_iff.mp h).1 rfl
  have hn : ∀ C ∈ W, (verts C).card = 3 := fun C h => (v.one C (ws h)).1
  have ht : ∀ C ∈ W, tau C = 1 := fun C h => (v.one C (ws h)).2.2
  have ep : pieces H I P J = insert P W := rfl
  rw [ep,Finset.sum_insert hp,Finset.sum_congr rfl hn,Finset.sum_const,smul_eq_mul] at n
  rw [ep,Finset.sum_insert hp,Finset.sum_congr rfl ht,Finset.sum_const,smul_eq_mul] at t
  change (verts (zone H I P J)).card = _ ∧ tau (zone H I P J) = _
  omega

theorem Stage78.impossible (d : Stage78 H I P) (tr : TightThrough 78) (sm : SmallInput)
    (np : (verts P).card ≠ 8) : False := by
  obtain ⟨S,U,v⟩ := d.divide sm tr np
  obtain ⟨hn,hm⟩ := d.totals v
  obtain ⟨A,sub,cnt,h2,dis⟩ := d.allocate v
  have hr := d.restored v sub h2 dis
  have old := restrict_tight78 tr
  exact finish_charges78 (large_contact (leaf_input old) (size_input old))
    d.padm d.pconn d.bp d.hw S.card U.card I.card hn hm cnt
    (fun x hx => d.bridge tr np (sub hx) (h2 x hx).1) hr

end PA757.Review

namespace PA757.Review

theorem no_critical78 : ¬ ∃ F, Critical78 F := by
  rintro ⟨F,h⟩
  have tr := tight_through78 Tables.psi_checked Tables.no21_checked Tables.small_checked 78 le_rfl
  obtain ⟨I,P,d,np⟩ := ready_stage78 Tables.psi_checked Tables.small_checked tr h
  exact d.impossible tr Tables.small_checked np

theorem exact78 : Chain.Exact 78 44 := PA757.exact78_iff.mpr no_critical78

theorem exact_choice78 (h : Chain.Exact 78 44) (F : Finset ℝ) (hf : Is45 (F : Set ℝ))
    (hn : F.card = 78) :
    ∃ T : Finset ℝ, T ⊆ F ∧ T.card = 44 ∧ IsSidon (T : Set ℝ) := by
  obtain ⟨S, hs, safe, hc⟩ := h.1 F hf hn
  have fin : S.Finite := F.finite_toSet.subset hs
  obtain ⟨U, rfl⟩ : ∃ U : Finset ℝ, (U : Set ℝ) = S := ⟨fin.toFinset,fin.coe_toFinset⟩
  rw [Set.ncard_coe_finset] at hc
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq hc
  refine ⟨T,sub.trans (Finset.coe_subset.mp hs),size,?_⟩
  intro a ha b hb c hcc d hd eq
  exact safe a (sub ha) b (sub hb) c (sub hcc) d (sub hd) eq

theorem sidon44 (F : Finset ℝ) (hf : Is45 (F : Set ℝ)) (hn : F.card = 78) :
    ∃ T : Finset ℝ, T ⊆ F ∧ T.card = 44 ∧ IsSidon (T : Set ℝ) :=
  exact_choice78 exact78 F hf hn

theorem sharp78 :
    (∀ A : Finset ℝ, fiveOnFour A → A.card = 78 →
      ∃ T ⊆ A, T.card = 44 ∧ uniqueSums T) ∧
    (∃ A : Finset ℝ, fiveOnFour A ∧ A.card = 78 ∧ ∀ T ⊆ A, uniqueSums T → T.card ≤ 44) := by
  constructor
  · intro A h n
    obtain ⟨T,t,m,s⟩ := sidon44 A (five_iff.mp h) n
    exact ⟨T,t,m,sums_iff.mpr s⟩
  obtain ⟨A,h,n,u⟩ := exact78.2
  refine ⟨A,five_iff.mpr h,n,?_⟩
  intro T t s
  simpa only [Set.ncard_coe_finset] using u ↑T (Finset.coe_subset.mpr t) (sums_iff.mp s)

/-- Literal lower statement, with the distance predicate and both sum orderings exposed. -/
theorem direct78 (A : Finset ℝ)
    (h : ∀ B ⊆ A, B.card = 4 →
      5 ≤ (B.biUnion fun a => (B.filter (a < ·)).image (fun b => b - a)).card)
    (n : A.card = 78) :
    ∃ T ⊆ A, T.card = 44 ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a ≤ b → c ≤ d →
        a + b = c + d → a = c ∧ b = d :=
  sharp78.1 A h n

#print distances
#print fiveOnFour
#print uniqueSums
#print Is45
#print IsSidon
#print Chain.Exact
#print Chain.Upper
#print Critical78
#check @return_to_67
#check @degree_four78
#check @simultaneous78
#check @Stage78.restored
#check @no_critical78
#check @exact78
#check @sidon44
#check @direct78
#check @sharp78

#print axioms Tables.trial_unrestricted

#print axioms Tables.small_checked

#print axioms Tables.no21_checked

#print axioms return_to_67

#print axioms degree_four78

#print axioms simultaneous78

#print axioms initial78

#print axioms tight_through78

#print axioms Stage78.pcard

#print axioms Stage78.after_eight

#print axioms Stage78.tools_of_other

#print axioms Stage78.totals

#print axioms Stage78.allocate

#print axioms Stage78.bridge

#print axioms Stage78.restored

#print axioms Stage78.impossible

#print axioms no_critical78

#print axioms exact78

#print axioms sidon44

#print axioms sharp78

#print axioms direct78

end PA757.Review
