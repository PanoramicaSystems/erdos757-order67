module

public import Inheritance

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Low incompatible pairs at value two. The only change from value one is
a possible tight four-component deletion, where two marks per component
suffice by Hall. A square of such pairs would force four low neighbours
in a linear triple system.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F : System α} {x y z p q : α}
    {e f P : Finset α} {M L : ℕ}

/-- The consequence of the crossing-link argument used here. -/
def CornerLaw (α : Type*) [DecidableEq α] (M L : ℕ) : Prop :=
  ∀ {H : System α}, Allowed H → CutFree H → H.card + 2 ≤ M →
    H.card < L → U H ≤ 2 → ∀ {e}, e ∈ H → ∀ {x v y}, x ∈ e → v ∈ e → y ∈ e →
      x ≠ y → v ≠ y → deg H x = 1 → deg H v = 3 → CubicCorner H v y

theorem nonadj_link_size (ha : InA H) (hne : x ≠ y) (hn : ¬ (adjGraph H).Adj x y)
    (hi : (isolates H {x,y}).card = 0) (hP : P ∈ linkDemands H (del H {x,y})) :
    2 ≤ P.card := by
  obtain ⟨e,he,rfl⟩ := linkDemands_mem.mp hP
  have heh := (Finset.mem_sdiff.mp he).1
  have hs : verts H \ verts (del H {x,y}) ⊆ {x,y} :=
    Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hi)
  have hsub := Finset.Subset.trans (Finset.sdiff_subset_sdiff (edge_subset_verts heh)
    (Finset.Subset.refl (verts (del H {x,y})))) hs
  have h1 : (e \ verts (del H {x,y})).card ≤ 1 := by
    by_contra! h
    have heq := Finset.eq_of_subset_of_card_le hsub
      (show ({x,y} : Finset α).card ≤ _ by rw [Finset.card_pair hne]; omega)
    have he' : ({x,y} : Finset α) ⊆ e := heq ▸ Finset.sdiff_subset
    exact hn (adj_iff_incident.mpr ⟨hne,e,heh,he' (by simp),he' (by simp)⟩)
  have := Finset.card_sdiff_add_card_inter e (verts (del H {x,y}))
  have hc := ha.1.card3 e heh
  omega

theorem Low.nonleaf_adj (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hc : CutFree H) (hm : H.card ≤ M) (hn : H.card ≤ L)
    (hu : U H ≤ 2) (hx : x ∈ verts H) (hy : y ∈ verts H)
    (dx : deg H x = 2) (dy : deg H y = 2) (hi : Incomp H x y) :
    (adjGraph H).Adj x y := by
  have hav := he.available_of_U ha hc hm (by omega) hx
  have hxy := hav.ne_of_incomp hi
  by_contra hnadj
  have hD := pair_loss_nonadj hnadj hxy
  obtain ⟨h0,h1,h2⟩ := he.pair_del ha hc hm hx hy hxy hi
  have hX : ({x,y} : Finset α) ⊆ verts H :=
    Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩
  have hs := del_ssubset hX ⟨x,by simp⟩
  by_cases hk : ncomp (del H {x,y}) ≤ 3
  · apply hl.links_obstruction he ha hc hm hn hav (del_pair_subset H x y)
    · omega
    · rw [removed_count hX,Finset.card_pair hxy]; omega
    · omega
  have hf := ha.mono hs.1
  have hb := hc.remark hs
  have hfM := (Finset.card_lt_card hs).trans_le hm
  have hw := weight_del_le ha.inA hX 0
  rw [Finset.sum_pair hxy] at hw
  have hz : weight H 0 = 0 := by simp [weight]
  simp only [Pi.zero_apply, Nat.zero_add, hz] at hw
  apply hav.not_meet_links ha.inA (del_pair_subset H x y)
  apply canMeet_of_two_marks hf.inA hb (by omega) (linkDemands_marks 0)
  · intro P hP
    exact nonadj_link_size ha.inA hxy hnadj (by omega) hP
  · intro C hC z hz _
    exact he.components_available hf hb hfM (by omega) C hC z hz

theorem CornerLaw.leaf_adj [Infinite α] (drop : CornerLaw α M L) (he : Earlier α M)
    (ha : Allowed H) (hc : CutFree H) (hm : H.card + 3 ≤ M) (hn : H.card < L)
    (hu : U H ≤ 2) (hx : x ∈ verts H) (hy : y ∈ verts H)
    (dx : deg H x = 1) (dy : deg H y ≤ 2) (hi : Incomp H x y) :
    (adjGraph H).Adj x y := by
  obtain ⟨e,he',hxe⟩ := in_verts_iff.mp hx
  obtain ⟨v,t,hxv,hxt,hvt,heq⟩ := exists_eq_triple (ha.inA.1.card3 e he') hxe
  have hv : v ∈ e := by rw [heq]; simp
  have ht : t ∈ e := by rw [heq]; simp
  have dvl := one_le_deg (mem_verts_of_mem he' hv)
  have dvu := ha.subcubic v
  by_cases dv : deg H v = 1
  · have hh := hc.double_leaf ha.inA he' hxe hv hxv dx dv
    have hxy := (he.available_of_U ha hc (by omega) (by omega) hx).ne_of_incomp hi
    rw [hh,verts_singleton] at hy
    exact adj_iff_incident.mpr ⟨hxy,e,he',hxe,hy⟩
  by_cases dv' : deg H v = 2
  · exact he.leaf_partner ha hc hm hu he' hxe hv dx dv' hy dy hi
  have d := drop ha hc (by omega) hn hu he' hxe hv ht hxt hvt dx (by omega)
  exact he.leaf_partner ha hc hm hu he' hxe ht dx d.degree hy dy hi

theorem Low.adj_two [Infinite α] (hl : Low α M L) (he : Earlier α M)
    (drop : CornerLaw α M L) (ha : Allowed H) (hc : CutFree H)
    (hm : H.card + 3 ≤ M) (hn : H.card < L) (hu : U H ≤ 2)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (dx : deg H x ≤ 2) (dy : deg H y ≤ 2)
    (hi : Incomp H x y) : (adjGraph H).Adj x y := by
  by_cases dx' : deg H x = 1
  · exact drop.leaf_adj he ha hc hm hn hu hx hy dx' dy hi
  by_cases dy' : deg H y = 1
  · exact (drop.leaf_adj he ha hc hm hn hu hy hx dy' dx hi.symm).symm
  have hlx := one_le_deg hx
  have hly := one_le_deg hy
  exact hl.nonleaf_adj he ha hc (by omega) hn.le hu hx hy (by omega) (by omega) hi

/-- A low vertex off a triple cannot meet all three of its points. -/
theorem low_not_full (ha : IsL3 H) (he : e ∈ H) (hx : x ∈ e) (hy : y ∈ e)
    (hz : z ∈ e) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (dp : deg H p ≤ 2) (hp : (adjGraph H).Adj p x)
    (hq : (adjGraph H).Adj p y) (hr : (adjGraph H).Adj p z) : False := by
  obtain ⟨hpx,f,hf,hpf,hxf⟩ := adj_iff_incident.mp hp
  obtain ⟨hpy,g,hg,hpg,hyg⟩ := adj_iff_incident.mp hq
  obtain ⟨hpz,k,hk,hpk,hzk⟩ := adj_iff_incident.mp hr
  have hn : p ∉ e := by
    rw [← tri_eq_of_subset (ha.card3 e he) hx hy hz hxy hxz hyz]
    simp [hpx,hpy,hpz]
  have hfg : f ≠ g := by
    intro h
    have hh := eq_of_two_common ha hf he hxy hxf (h.symm ▸ hyg) hx hy
    exact hn (hh ▸ hpf)
  have hfk : f ≠ k := by
    intro h
    have hh := eq_of_two_common ha hf he hxz hxf (h.symm ▸ hzk) hx hz
    exact hn (hh ▸ hpf)
  have hgk : g ≠ k := by
    intro h
    have hh := eq_of_two_common ha hg he hyz hyg (h.symm ▸ hzk) hy hz
    exact hn (hh ▸ hpg)
  have := three_le_deg hf hg hk hpf hpg hpk hfg hfk hgk
  omega

theorem no_clique_four_low (ha : IsL3 H)
    (dx : deg H x ≤ 2) (dy : deg H y ≤ 2) (dp : deg H p ≤ 2) (dq : deg H q ≤ 2)
    (axy : (adjGraph H).Adj x y) (axp : (adjGraph H).Adj x p)
    (axq : (adjGraph H).Adj x q) (ayp : (adjGraph H).Adj y p)
    (ayq : (adjGraph H).Adj y q) (apq : (adjGraph H).Adj p q) : False := by
  obtain ⟨hxy,e,he,hxe,hye⟩ := adj_iff_incident.mp axy
  obtain ⟨hxp,f,hf,hxf,hpf⟩ := adj_iff_incident.mp axp
  obtain ⟨hxq,g,hg,hxg,hqg⟩ := adj_iff_incident.mp axq
  by_cases h : e = f
  · exact low_not_full ha he hxe hye (h.symm ▸ hpf) hxy hxp ayp.ne dq
      axq.symm ayq.symm apq.symm
  rcases eq_of_two_of_deg dx he hf hxe hxf h hg hxg with h|h
  · exact low_not_full ha he hxe hye (h ▸ hqg) hxy hxq ayq.ne dp
      axp.symm ayp.symm apq
  · exact low_not_full ha hf hxf hpf (h ▸ hqg) hxp hxq apq.ne dy
      axy.symm ayp ayq

theorem Low.noSquare [Infinite α] (hl : Low α M L) (he : Earlier α M)
    (drop : CornerLaw α M L) (ha : Allowed H) (hc : CutFree H)
    (hm : H.card + 3 ≤ M) (hn : H.card < L) (hu : U H ≤ 2)
    (hxy : x ≠ y) (hpq : p ≠ q)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (hp : p ∈ verts H) (hq : q ∈ verts H)
    (dx : deg H x ≤ 2) (dy : deg H y ≤ 2) (dp : deg H p ≤ 2) (dq : deg H q ≤ 2)
    (ixp : Incomp H x p) (ixq : Incomp H x q)
    (iyp : Incomp H y p) (iyq : Incomp H y q) : False := by
  have axp := hl.adj_two he drop ha hc hm hn hu hx hp dx dp ixp
  have axq := hl.adj_two he drop ha hc hm hn hu hx hq dx dq ixq
  have ayp := hl.adj_two he drop ha hc hm hn hu hy hp dy dp iyp
  have ayq := hl.adj_two he drop ha hc hm hn hu hy hq dy dq iyq
  have axy : (adjGraph H).Adj x y := by
    by_contra h
    exact he.noFork ha hc hu (by omega)
      ⟨hp,hx,hy,dp,dx,dy,axp.symm.ne,ayp.symm.ne,hxy,h,ixp.symm,iyp.symm⟩
  have apq : (adjGraph H).Adj p q := by
    by_contra h
    exact he.noFork ha hc hu (by omega)
      ⟨hx,hp,hq,dx,dp,dq,axp.ne,axq.ne,hpq,h,ixp,ixq⟩
  exact no_clique_four_low ha.inA.1 dx dy dp dq axy axp axq ayp ayq apq

end PA757
