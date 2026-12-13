module

public import Opposite
public import CornerCut

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Section 7. First delete the common cubic neighbour, then the two corners
of the resulting leaf. The two-corner residue is connected, and the leaf
is the only extra isolate.
-/

@[expose] public section

open E757
namespace PA757.AtMost

variable {α : Type*} [DecidableEq α] {K F : System α} {M : ℕ}
    {v a b x y : α} {e f g : Finset α}

structure Arms (K : System α) (v a b : α) (M : ℕ) : Prop where
  allowed : Allowed K
  free : CutFree K
  value : U K ≤ 3
  size : K.card + 3 = M
  earlier : Earlier α M
  low : Low α M (M+1)
  edge : ({v,a,b} : Finset α) ∈ K
  dv : deg K v = 1
  da : deg K a = 2
  db : deg K b = 2

namespace Arms

variable (h : Arms K v a b M)

include h in
theorem cut :
    ∃ f g, CornerCut K (del K {a,b}) {v,a,b} f g ∧ a ∈ f ∧ b ∈ g := by
  let e : Finset α := {v,a,b}
  have he := h.edge
  obtain ⟨va,vb,ab⟩ := triple_ne h.allowed.inA.1 he
  obtain ⟨f,hf,haf,hfe⟩ := exists_other_edge h.da he (by simp)
  obtain ⟨g,hg,hbg,hge⟩ := exists_other_edge h.db he (by simp)
  have hfg : f ≠ g := by
    intro eq
    exact hfe (eq_of_two_common h.allowed.inA.1 hf he ab haf (eq.symm ▸ hbg)
      (by simp) (by simp))
  have ha := mem_verts_of_mem hf haf
  have hb := mem_verts_of_mem hg hbg
  have hY : ({a,b} : Finset α) ⊆ verts K :=
    Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
  have hF := del_ssubset hY (Finset.insert_nonempty _ _)
  have hi : v ∈ isolates K {a,b} := by
    apply isolated_of_meets (mem_verts_of_mem he (by simp)) (by simp [va,vb])
    intro d hd hvd
    rw [leaf_only h.dv he (by simp) hd hvd]
    exact ⟨a,Finset.mem_inter.mpr ⟨by simp,by simp⟩⟩
  have da := h.da
  have db := h.db
  have t : CanPrescribe K {a,b} := by
    apply prescribe_pair_iff.mpr
    intro hn
    have hm := h.size
    have hu := h.value
    have hp := Finset.card_pos.mpr (show (isolates K {a,b}).Nonempty from ⟨v,hi⟩)
    obtain ⟨h0,h1,h2⟩ := h.earlier.pair_del h.allowed h.free (by omega) ha hb ab hn
    have h3 := pair_loss_le h.allowed.inA ab
    omega
  have drop := (canPrescribe_iff h.allowed.inA).mp t
  rw [Finset.card_pair ab] at drop
  refine ⟨f,g,⟨hF,?_,⟨a,Finset.mem_inter.mpr ⟨by simp,haf⟩⟩,
    ⟨b,Finset.mem_inter.mpr ⟨by simp,hbg⟩⟩,⟨hfe.symm,hge.symm,hfg⟩,?_,?_,drop⟩,haf,hbg⟩
  · have hsub : ({e,f,g} : System α) ⊆ K \ del K {a,b} := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl
      · exact Finset.mem_sdiff.mpr ⟨he,fun h =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 (show a ∈ e by simp [e]) (by simp)⟩
      · exact Finset.mem_sdiff.mpr ⟨hf,fun h =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 haf (by simp)⟩
      · exact Finset.mem_sdiff.mpr ⟨hg,fun h =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hbg (by simp)⟩
    have hc := pair_loss_eq K a b
    have hp : 0 < ((K.filter (a ∈ ·)) ∩ K.filter (b ∈ ·)).card :=
      Finset.card_pos.mpr ⟨e,Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨he,by simp [e]⟩,Finset.mem_filter.mpr ⟨he,by simp [e]⟩⟩⟩
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [e,Ne.symm hfe,Ne.symm hge]),Finset.card_pair hfg]
    omega
  · exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hi).1,removed_subset hY⟩
  · rw [Finset.sum_insert (by simp [va,vb]),Finset.sum_pair ab,h.dv,da,db]
    decide

end Arms

structure Core (K F : System α) (v a b : α) (f g : Finset α) (M : ℕ) : Prop where
  arms : Arms K v a b M
  cut : CornerCut K F {v,a,b} f g
  af : a ∈ f
  bg : b ∈ g
  conn : Connected F
  excess : Excess F (remark K F 0) ≤ 26
  gone : verts K \ verts F = {v,a,b}

theorem Arms.core [Infinite α] (h : Arms K v a b M) :
    ∃ f g, Core K (del K {a,b}) v a b f g M := by
  obtain ⟨f,g,hc,haf,hbg⟩ := h.cut
  let F := del K {a,b}
  let e : Finset α := {v,a,b}
  have ha := h.allowed.mono hc.sub.1
  have hb := h.free.remark hc.sub
  have hm := h.size
  have hs := Finset.card_sdiff_add_card_eq_card hc.sub.1
  rw [hc.lost_size] at hs
  have hd : ∀ x ∈ verts F, deg F x + remark K F 0 x ≤ 3 := by
    intro x hx
    rw [remark_apply hx, Pi.zero_apply, Nat.zero_add, ← deg_split hc.sub.1]
    exact h.allowed.subcubic x
  have hcost := Low.cost_all_bad h.low h.earlier ha hb (by omega) (by omega) hd hc.bad
  have contacts := hc.contacts h.allowed.inA
  have hu' : Excess F (remark K F 0) ≤ 24 + 2 * (ncomp F : ℤ) -
      9 * (((verts K \ verts F) \ e).card : ℤ) := by
    have hdeg : ((verts K \ verts F) \ e).card ≤
        ∑ x ∈ (verts K \ verts F) \ e, deg K x := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum (fun _ hx =>
        one_le_deg (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1)
    have hv := Finset.card_sdiff_add_card_eq_card hc.gone
    rw [h.allowed.inA.1.card3 _ hc.edges.1] at hv
    have hv' := Finset.card_sdiff_add_card_eq_card (verts_mono hc.sub.1)
    have hw := hc.weight h.allowed.inA
    have ht := hc.drop
    have hu := h.value
    rw [Excess_eq]
    unfold U at hu ⊢
    rw [h.free.ncomp_eq_one h.allowed.inA] at hu
    unfold F e at *
    omega
  unfold F e at *
  have hk : ncomp (del K {a,b}) = 1 := by
    by_contra hn
    obtain ⟨x,hx⟩ := Finset.card_pos.mp
      (show 0 < (anchors (del K {a,b}) (remark K (del K {a,b}) 0)).card by omega)
    have hpos : 1 ≤ ncomp (del K {a,b}) := by
      rw [ncomp_eq_card_comps]
      exact Finset.card_pos.mpr ⟨compOf _ x,mem_comps.mpr ⟨x,anchors_vertices hx,rfl⟩⟩
    omega
  have hzero := Finset.card_eq_zero.mp
    (show ((verts K \ verts (del K {a,b})) \ ({v,a,b} : Finset α)).card = 0 by omega)
  exact ⟨f,g,h,hc,haf,hbg,connected_of_ncomp ha.inA hk,by omega,
    Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hzero) hc.gone⟩

namespace Core

variable (h : Core K F v a b f g M)

include h in
theorem allowed : Allowed F := h.arms.allowed.mono h.cut.sub.1

include h in
theorem enough : Sufficient F (remark K F 0) := h.arms.free.remark h.cut.sub

include h in
theorem count : F.card + 6 = M := by
  have hm := Finset.card_sdiff_add_card_eq_card h.cut.sub.1
  rw [h.cut.lost_size] at hm
  have hs := h.arms.size
  omega

include h in
theorem survives (hx : x ∈ verts K) (hn : x ∉ ({v,a,b} : Finset α)) : x ∈ verts F := by
  by_contra hno
  apply hn
  rw [← h.gone]
  exact Finset.mem_sdiff.mpr ⟨hx,hno⟩

theorem marked (hx : x ∈ verts F) (he : e ∈ K \ F) (hxe : x ∈ e) :
    0 < remark K F 0 x := by
  rw [remark_apply hx,Pi.zero_apply,Nat.zero_add]
  exact one_le_deg (mem_verts_of_mem he hxe)

include h in
theorem forbidden (dx : deg K x ≤ 2) (hx : x ∈ f) (hy : x ∈ g)
    (hn : x ∉ ({v,a,b} : Finset α)) : False := by
  have ⟨_,hf,hg⟩ := h.cut.edges
  obtain ⟨e,he,hxe⟩ := in_verts_iff.mp (h.survives (mem_verts_of_mem hf hx) hn)
  have hm : e ∈ K \ F := by
    rw [h.cut.lost]
    rcases eq_of_two_of_deg dx hf hg hx hy h.cut.distinct.2.2
      (h.cut.sub.1 he) hxe with rfl|rfl <;> simp
  exact (Finset.mem_sdiff.mp hm).2 he

end Core
end PA757.AtMost
