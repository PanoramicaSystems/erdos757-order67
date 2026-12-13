module

public import FourRows
public import CornerCut

/-!
Pan Arabica Systems, private, 12 December 2026.
A degree-one point with two degree-two corners in an order with U at most three.
The two corners are compatible. The two exterior pairs all survive, and are
unavailable in the remaining connected system.
-/
@[expose] public section
open E757
namespace PA757.Four
variable {α : Type*} [DecidableEq α] {K R : System α} {u v w i a j b : α}
    {M : ℕ} {e f g : Finset α}

private theorem corner_cut (he : Earlier α M) (ha : Allowed K) (hc : CutFree K)
    (hs : K.card ≤ M) (hu : U K ≤ 3)
    (h : ({u,v,w} : Finset α) ∈ K)
    (du : deg K u = 1) (dv : deg K v = 2) (dw : deg K w = 2) :
    ∃ i a j b, CornerCut K (del K {v,w}) {u,v,w} {v,i,a} {w,j,b} := by
  obtain ⟨uv,uw,vw⟩ := triple_ne ha.inA.1 h
  have hv := mem_verts_of_mem h (show v ∈ ({u,v,w} : Finset α) by simp)
  have hw := mem_verts_of_mem h (show w ∈ ({u,v,w} : Finset α) by simp)
  obtain ⟨f,hf,hvf,nf⟩ := exists_other_edge dv h (by simp)
  obtain ⟨g,hg,hwg,ng⟩ := exists_other_edge dw h (by simp)
  have fg : f ≠ g := by
    intro eq
    exact nf (eq_of_two_common ha.inA.1 hf h vw hvf (eq.symm ▸ hwg) (by simp) (by simp))
  let X : Finset α := {v,w}
  let F := del K X
  let t : Finset α := {u,v,w}
  have hX : X ⊆ verts K :=
    Finset.insert_subset_iff.mpr ⟨hv,Finset.singleton_subset_iff.mpr hw⟩
  have hF := del_ssubset hX (Finset.insert_nonempty _ _)
  have h₁ : u ∈ isolates K X := by
    apply isolated_of_meets (mem_verts_of_mem h (by simp)) (by simp [X,uv,uw])
    intro d hd hud
    rw [leaf_only du h (by simp) hd hud]
    exact ⟨v,Finset.mem_inter.mpr ⟨by simp,by simp [X]⟩⟩
  have hcut : K \ F = {t,f,g} := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdK,hn⟩ := Finset.mem_sdiff.mp hd
      obtain ⟨x,hxd,hx⟩ := Finset.not_disjoint_iff.mp (show ¬ Disjoint d X from
        fun hp => hn (Finset.mem_filter.mpr ⟨hdK,hp⟩))
      simp only [X,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · rcases eq_of_two_of_deg dv.le h hf (by simp) hvf nf.symm hdK hxd with eq|eq <;>
          simp [eq,t]
      · rcases eq_of_two_of_deg dw.le h hg (by simp) hwg ng.symm hdK hxd with eq|eq <;>
          simp [eq,t]
    · intro hd
      have lost : ∀ {p : α}, p ∈ X → ∀ {o}, o ∈ K → p ∈ o → o ∈ K \ F :=
        fun {_} hp {_} ho hpo => Finset.mem_sdiff.mpr ⟨ho,fun hm =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp hm).2 hpo hp⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl
      · exact lost (p := v) (by simp [X]) h (by simp [t])
      · exact lost (by simp [X]) hf hvf
      · exact lost (by simp [X]) hg hwg
  have hτ : tau K = tau F + 2 := by
    have hp : CanPrescribe K {v,w} := by
      apply prescribe_pair_iff.mpr
      intro hi
      obtain ⟨h0,h1,h2⟩ := he.pair_del ha hc hs hv hw vw hi
      have hn := Finset.card_pos.mpr (show (isolates K X).Nonempty from ⟨u,h₁⟩)
      have hs' : (K \ F).card = 3 := by
        rw [hcut,Finset.card_insert_of_notMem (by simp [t,nf.symm,ng.symm]),
          Finset.card_pair fg]
      dsimp only [F,X] at *
      omega
    have hh := (canPrescribe_iff ha.inA).mp hp
    rwa [Finset.card_pair vw] at hh
  obtain ⟨i,a,-,-,-,hf'⟩ := exists_eq_triple (ha.inA.1.card3 _ hf) hvf
  obtain ⟨j,b,-,-,-,hg'⟩ := exists_eq_triple (ha.inA.1.card3 _ hg) hwg
  refine ⟨i,a,j,b,?_⟩
  rw [←hf',←hg']
  exact ⟨hF,hcut,⟨v,Finset.mem_inter.mpr ⟨by simp,hvf⟩⟩,⟨w,Finset.mem_inter.mpr
    ⟨by simp,hwg⟩⟩,⟨nf.symm,ng.symm,fg⟩,
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp h₁).1,removed_subset hX⟩,by
      rw [Finset.sum_insert (by simp [uv,uw]),Finset.sum_pair vw,du,dv,dw]; decide,hτ⟩

/-- The part of the support calculation valid even if the exterior pairs meet. -/
structure Support (K R : System α) (u v w i a j b : α) (M : ℕ) : Prop where
  k_allowed : Allowed K
  cut : CornerCut K R {u,v,w} {v,i,a} {w,j,b}
  gone : verts K \ verts R = {u,v,w}
  size : R.card + 6 ≤ M
  connected : Connected R
  potential : U R ≤ 24
  sufficient : Sufficient R (remark K R 0)
  ends : anchors R (remark K R 0) = {i,a,j,b}

private theorem account [Infinite α] (he : Earlier α M) (hl : Low α M (M+1))
    (ha : Allowed K) (hc : CutFree K) (hs : K.card + 3 ≤ M) (hu : U K ≤ 3)
    (h : CornerCut K R e f g) :
    verts K \ verts R = e ∧ R.card + 6 ≤ M ∧ Connected R ∧ U R ≤ 24 := by
  have hcard := Finset.card_sdiff_add_card_eq_card h.sub.1
  rw [h.lost_size] at hcard
  have hd : ∀ x ∈ verts R, deg R x + remark K R 0 x ≤ 3 := by
    intro x hx
    rw [remark_apply hx, Pi.zero_apply, Nat.zero_add, ← deg_split h.sub.1]
    exact ha.subcubic x
  have hw := h.weight ha.inA
  have hs' : ((verts K \ verts R) \ e).card ≤
      ∑ x ∈ (verts K \ verts R) \ e, deg K x := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun _ hx =>
      one_le_deg (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1)
  have hv := Finset.card_sdiff_add_card_eq_card h.gone
  rw [ha.inA.1.card3 _ h.edges.1] at hv
  have hv' := Finset.card_sdiff_add_card_eq_card (verts_mono h.sub.1)
  have ht := h.drop
  have hcost := hl.cost_all_bad he (ha.mono h.sub.1) (hc.remark h.sub)
    (by omega) (by omega) hd h.bad
  rw [Excess_eq] at hcost
  have hc' := hc.connected.ncomp_eq_one ha.inA
  have hb : ncomp R = 1 ∧ ((verts K \ verts R) \ e).card = 0 := by
    by_contra hn
    have hp : 0 < (anchors R (remark K R 0)).card := by
      have := h.contacts ha.inA
      unfold U at hcost hu
      omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
    have hk : 0 < ncomp R := by
      rw [ncomp_eq_card_comps]
      exact Finset.card_pos.mpr ⟨compOf R x,mem_comps.mpr ⟨x,anchors_vertices hx,rfl⟩⟩
    unfold U at hcost hu
    omega
  exact ⟨Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
    (Finset.card_eq_zero.mp hb.2)) h.gone,by omega,
    connected_of_ncomp (ha.mono h.sub.1).inA hb.1,by unfold U at hu ⊢; omega⟩

private theorem arm_ends (ha : InA K)
    (h : CornerCut K R {u,v,w} {v,i,a} {w,j,b})
    (hgone : verts K \ verts R = {u,v,w}) :
    anchors R (remark K R 0) = {i,a,j,b} := by
  have away : ∀ {t : Finset α} {y z : α}, t ∈ K → ({u,v,w} : Finset α) ≠ t →
      y ∈ ({u,v,w} : Finset α) → y ∈ t → y ≠ z → z ∈ t →
      z ∈ verts R := by
    intro t y z ht hn hy hyt yz hz
    by_contra hzr
    have hzs : z ∈ ({u,v,w} : Finset α) := hgone ▸
      (Finset.mem_sdiff.mpr ⟨mem_verts_of_mem ht hz,hzr⟩ : z ∈ verts K \ verts R)
    exact hn (eq_of_two_common ha.1 h.edges.1 ht yz hy hzs hyt hz)
  obtain ⟨vi,va,-⟩ := triple_ne ha.1 h.edges.2.1
  obtain ⟨wj,wb,-⟩ := triple_ne ha.1 h.edges.2.2
  have hv : ({i,a,j,b} : Finset α) ⊆ verts R :=
    Finset.insert_subset_iff.mpr
      ⟨away h.edges.2.1 h.distinct.1 (by simp) (by simp) vi (by simp),
      Finset.insert_subset_iff.mpr
        ⟨away h.edges.2.1 h.distinct.1 (by simp) (by simp) va (by simp),
        Finset.insert_subset_iff.mpr
          ⟨away h.edges.2.2 h.distinct.2.1 (by simp) (by simp) wj (by simp),
          Finset.singleton_subset_iff.mpr
            (away h.edges.2.2 h.distinct.2.1 (by simp) (by simp) wb (by simp))⟩⟩⟩
  ext x
  rw [mem_anchors]
  constructor
  · rintro ⟨hx,hp⟩
    rw [remark_apply hx,Pi.zero_apply,zero_add,deg_mem_iff,in_verts_iff,h.lost] at hp
    have hn : x ∉ ({u,v,w} : Finset α) := fun hx' => (Finset.mem_sdiff.mp (h.gone hx')).2 hx
    obtain ⟨t,ht,hxt⟩ := hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact (hn hxt).elim
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hn hxt ⊢
      tauto
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hn hxt ⊢
      tauto
  · intro hx
    refine ⟨hv hx,?_⟩
    rw [remark_apply (hv hx),Pi.zero_apply,zero_add,deg_mem_iff,in_verts_iff,h.lost]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with hx|hx|hx|hx
    · exact ⟨{v,i,a},by simp,by simp [hx]⟩
    · exact ⟨{v,i,a},by simp,by simp [hx]⟩
    · exact ⟨{w,j,b},by simp,by simp [hx]⟩
    · exact ⟨{w,j,b},by simp,by simp [hx]⟩

theorem support [Infinite α] (he : Earlier α M) (hl : Low α M (M+1))
    (ha : Allowed K) (hc : CutFree K) (hs : K.card + 3 ≤ M) (hu : U K ≤ 3)
    (h : ({u,v,w} : Finset α) ∈ K)
    (du : deg K u = 1) (dv : deg K v = 2) (dw : deg K w = 2) :
    ∃ i a j b, Support K (del K {v,w}) u v w i a j b M := by
  obtain ⟨i,a,j,b,hc'⟩ := corner_cut he ha hc (by omega) hu h du dv dw
  obtain ⟨hg,hm,hn,hp⟩ := account he hl ha hc hs hu hc'
  exact ⟨i,a,j,b,ha,hc',hg,hm,hn,hp,hc.remark hc'.sub,arm_ends ha.inA hc' hg⟩

namespace Support
variable (h : Support K R u v w i a j b M)
include h

theorem sub : ({i,a,j,b} : Finset α) ⊆ verts R := by
  rw [←h.ends]
  exact anchors_vertices

theorem residue (he : Earlier α M) (card : ({i,a,j,b} : Finset α).card = 4) :
    Residue R {i,a,j,b} M := by
  have hp : ∀ x ∈ ({i,a,j,b} : Finset α), 0 < remark K R 0 x := by
    intro x hx
    exact (mem_anchors.mp (h.ends.symm ▸ hx)).2
  refine ⟨he,h.k_allowed.mono h.cut.sub.1,h.size,h.connected,h.potential,
    card,h.sub,?_,?_,?_⟩
  · have hs := remark_pins (I := ({i,a,j,b} : Finset α)) h.sufficient
      (fun x hx hh => h.ends ▸ mem_anchors.mpr ⟨hx,hh⟩)
    rwa [Finset.inter_eq_right.mpr h.sub] at hs
  · intro x hx
    have hx' := hp x hx
    rw [remark_apply (h.sub hx),Pi.zero_apply,zero_add] at hx'
    have hx₁ := deg_split h.cut.sub.1 x
    have hx₂ := h.k_allowed.subcubic x
    omega
  · intro x hx
    exact h.cut.bad x (h.ends.symm ▸ hx)

end Support
end PA757.Four
