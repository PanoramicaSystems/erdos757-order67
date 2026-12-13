module

public import CubicAPI
public import ThreePieces
public import LeafFacts
public import MarkedComponents
public import LinkObstruction
public import LinkLift

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
The three links and six distinct surviving terminals at a cubic deletion.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H K C D : System α} {b : α → ℕ}
  {e f : Finset α} {x y : α}

/-- Ambient assumptions common to the least U-obstruction and a cubic
system whose proper subsystems are eligible for the earlier bounds. -/
structure CubicSetting (H : System α) : Prop where
  earlier : Earlier α H.card
  free : CutFree H
  inA : InA H
  subcubic : Subcubic H
  proper : ∀ K ⊂ H, Allowed K

theorem Minimum.cubicSetting (hm : Minimum H) : CubicSetting H :=
  ⟨hm.earlier,hm.free,hm.allowed.inA,hm.allowed.subcubic,fun _ hs => hm.allowed.mono hs.1⟩

/-- Data used in both the disconnected and connected cases. -/
structure CubicPorts (H K D : System α) (b : α → ℕ) (x : α) : Prop where
  minH : CubicSetting H
  low : Low α H.card (H.card + 1)
  degree : deg H x = 3
  available : Available H x
  sub : K ⊆ H
  card : K.card + 3 = H.card
  verts_eq : verts K = (verts H).erase x
  covers : tau H = tau K + 1
  marks : UsesMarks K b D
  sufficient : Sufficient K b
  weight_eq : weight K b = 6
  full : ∀ y ∈ verts K, 0 < b y → y ∈ verts D
  count : D.card = 3
  pairs : ∀ e ∈ D, e.card = 2
  free : FreePairs K D
  old : ∀ e ∈ D, insert x e ∈ H
  complete : ∀ e ∈ H \ K, e ∩ verts K ∈ D ∧ insert x (e ∩ verts K) = e
  low_mark : ∀ y ∈ verts K, 0 < b y → deg K y ≤ 2
  excess : Excess K b ≤ 5 + 2 * (ncomp K : ℤ)
  failure : ¬ CanMeet K D

theorem Minimum.deletion_survives (hm : Minimum H) (hl : Low α H.card (H.card + 1))
    (x : α) : verts (del H {x}) = (verts H).erase x := by
  have ha := hm.allowed.inA
  have hn := (hl hm.allowed hm.free (Nat.lt_succ_self _)).noLeaf hm.negative.le
  ext y
  constructor
  · intro hy
    exact Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp
      (disjoint_verts_del H {x}) hy (Finset.mem_singleton.mpr h),
      verts_mono (del_subset _ _) hy⟩
  · intro hy
    obtain ⟨hyx,hy⟩ := Finset.mem_erase.mp hy
    by_contra hfail
    have here : ∀ e ∈ H, y ∈ e → x ∈ e := by
      intro e he hye
      by_contra hxe
      exact hfail (mem_verts_of_mem (Finset.mem_filter.mpr
        ⟨he,Finset.disjoint_singleton_right.mpr hxe⟩) hye)
    have hlow : deg H y ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro e he f hf
      obtain ⟨he,hye⟩ := Finset.mem_filter.mp he
      obtain ⟨hf,hyf⟩ := Finset.mem_filter.mp hf
      exact eq_of_two_common ha.1 he hf hyx hye (here e he hye) hyf (here f hf hyf)
    exact hn y (hlow.antisymm (one_le_deg hy))

theorem CubicSetting.ports (hm : CubicSetting H) (hn : U H < 0) (hav : Available H x)
    (hno : verts (del H {x}) = (verts H).erase x) (hx : deg H x = 3)
    (hl : Low α H.card (H.card + 1)) :
    CubicPorts H (del H {x}) (linkDemands H (del H {x})) (remark H (del H {x}) 0) x := by
  let K := del H {x}
  have ha := hm.inA
  have hxH : x ∈ verts H := mem_verts_of_deg_pos (by omega)
  have hs : K ⊂ H := del_strict hxH
  have hcard : K.card + 3 = H.card := by
    have hc := card_eq_card_del_add_deg H x
    rw [hx] at hc
    exact hc.symm
  have hv : verts K = (verts H).erase x := hno
  have hdiff : verts H \ verts K = {x} := by
    rw [hv]
    ext y
    simp only [Finset.mem_sdiff,Finset.mem_erase, Finset.mem_singleton]
    grind
  have hs0 : (isolates H {x}).card = 0 := by
    change ((verts H \ verts K) \ {x}).card = 0
    rw [hdiff];simp
  have hr : ∀ e ∈ H \ K, insert x (e ∩ verts K) = e := by
    intro e he
    obtain ⟨he,hd⟩ := Finset.mem_sdiff.mp he
    have hxe : x ∈ e := by
      by_contra hnx
      exact hd (Finset.mem_filter.mpr ⟨he,Finset.disjoint_singleton_right.mpr hnx⟩)
    ext y
    rw [hv,Finset.mem_insert,Finset.mem_inter,Finset.mem_erase]
    exact ⟨fun h => h.elim (fun h => h.symm ▸ hxe) And.left,
      fun hy => or_iff_not_imp_left.mpr fun hne => ⟨hy,hne,mem_verts_of_mem he hy⟩⟩
  have hcount : (linkDemands H K).card = 3 := by
    unfold linkDemands
    rw [Finset.card_image_of_injOn, single_loss_eq, hx]
    intro e he f hf heq
    exact (hr e he).symm.trans ((congrArg (insert x) heq).trans (hr f hf))
  have hw : weight K (remark H K 0) = 6 := by
    have h := weight_remark_balance ha hs.1 0
    rw [hdiff, Finset.sum_singleton, single_loss_eq, hx] at h
    have h0 : weight H 0 = 0 := by simp [weight]
    rw [h0,Pi.zero_apply] at h
    omega
  refine ⟨hm,hl,hx,hav,hs.1,hcard,hv,(available_iff ha).mp hav,linkDemands_marks _,
    hm.free.remark hs,hw,?_,hcount,fun _ h => single_links_are_pairs ha hxH hs0 h,
    linkDemands_freePairs ha hs.1,?_,?_,?_,?_,hav.not_meet_links ha (Finset.Subset.refl _)⟩
  · intro y hy h
    rw [remark_apply hy,Pi.zero_apply,Nat.zero_add] at h
    obtain ⟨e,he,hye⟩ := in_verts_iff.mp (mem_verts_of_deg_pos h)
    exact mem_verts_of_mem (linkDemands_mem.mpr ⟨e,he,rfl⟩) (Finset.mem_inter.mpr ⟨hye,hy⟩)
  · intro e he
    obtain ⟨g,hg,rfl⟩ := linkDemands_mem.mp he
    exact (hr g hg).symm ▸ (Finset.mem_sdiff.mp hg).1
  · exact fun e he => ⟨linkDemands_mem.mpr ⟨e,he,rfl⟩,hr e he⟩
  · intro y hy h
    rw [remark_apply hy,Pi.zero_apply,Nat.zero_add] at h
    have h1 := deg_split hs.1 y
    have h2 := hm.subcubic y
    dsimp [K] at h1
    omega
  · have hu := U_del ha hm.free.connected (Finset.singleton_subset_iff.mpr hxH)
    rw [Finset.card_singleton,hs0,single_loss_eq,hx] at hu
    have ht := (available_iff ha).mp hav
    dsimp [K] at hw
    rw [Excess_eq,hw]
    omega

theorem Minimum.ports (hm : Minimum H) (hl : Low α H.card (H.card + 1))
    (hx : deg H x = 3) :
    CubicPorts H (del H {x}) (linkDemands H (del H {x})) (remark H (del H {x}) 0) x := by
  have hxH : x ∈ verts H := mem_verts_of_deg_pos (by omega)
  have hav := hm.earlier.available_of_U hm.allowed hm.free le_rfl
    (by have := hm.negative; omega) hxH
  exact hm.cubicSetting.ports hm.negative hav (hm.deletion_survives hl x) hx hl

namespace CubicPorts

theorem allowed (h : CubicPorts H K D b x) : Allowed K :=
  h.minH.proper K ⟨h.sub,fun hs => by
    have := Finset.card_le_card hs
    have := h.card
    omega⟩

theorem order (h : CubicPorts H K D b x) : K.card < H.card := by
  have := h.card; omega

theorem xnot (h : CubicPorts H K D b x) : x ∉ verts K := by
  rw [h.verts_eq]; simp

theorem point (h : CubicPorts H K D b x) (he : e ∈ D) (hy : y ∈ e) : y ∈ verts K :=
  h.marks.onVerts (mem_verts_of_mem he hy)

theorem marked (h : CubicPorts H K D b x) (he : e ∈ D) (hy : y ∈ e) : 0 < b y :=
  (one_le_deg (mem_verts_of_mem he hy)).trans (h.marks.count y (h.point he hy))

theorem small (h : CubicPorts H K D b x) (he : e ∈ D) (hy : y ∈ e) : deg K y ≤ 2 :=
  h.low_mark y (h.point he hy) (h.marked he hy)

theorem disjoint (h : CubicPorts H K D b x) (he : e ∈ D) (hf : f ∈ D) (hne : e ≠ f) :
    Disjoint e f := by
  have hxe : x ∉ e := fun hyp => h.xnot (h.point he hyp)
  have hxf : x ∉ f := fun hyp => h.xnot (h.point hf hyp)
  apply Finset.disjoint_left.mpr
  intro y hye hyf
  apply hne
  have hyx : y ≠ x := fun hyp => hxe (hyp ▸ hye)
  have h1 := eq_of_two_common h.minH.inA.1 (h.old e he) (h.old f hf) hyx
    (Finset.mem_insert_of_mem hye) (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem hyf) (Finset.mem_insert_self _ _)
  simpa [hxe,hxf] using congrArg (fun t : Finset α => t.erase x) h1

theorem nonempty (h : CubicPorts H K D b x) : K.Nonempty := by
  rcases K.eq_empty_or_nonempty with hK|hK
  · have := h.weight_eq
    simp [hK,weight,verts] at this
  · exact hK

theorem three (h : CubicPorts H K D b x) : ncomp K ≤ 3 := by
  have := h.sufficient.two_le_weight
  have := h.weight_eq
  omega

theorem component_available (h : CubicPorts H K D b x) (C : System α) (hc : C ∈ comps K)
    (y : α) (hy : y ∈ verts C) (hm : 0 < b y) : Available C y := by
  have he := h.minH.earlier
  have hK := h.allowed
  have hu := he.component_budget hK h.sufficient h.order hc
  apply he.available_anchor (hK.component hc) (connected_component hK.inA hc)
    (h.sufficient.component hc) _ _ hy
  · rwa [restrictMarks_apply hy]
  · exact (Finset.card_le_card (isClosedIn_of_mem_comps hc).1).trans h.order.le
  · rw [excess_restrict]
    have := h.excess
    have := h.three
    omega

theorem count_le_two (h : CubicPorts H K D b x) : ncomp K ≤ 2 := by
  by_contra! hn
  apply h.failure
  exact canMeet_of_two_marks h.allowed.inA h.sufficient (by rw [h.weight_eq]; omega)
    h.marks (fun e he => (h.pairs e he).ge) h.component_available

theorem potential (h : CubicPorts H K D b x) (hc : Connected K) : U K ≤ 3 := by
  have hu := h.excess
  rw [Excess_eq,h.weight_eq,hc.ncomp_eq_one h.allowed.inA] at hu
  omega

end CubicPorts
end PA757
