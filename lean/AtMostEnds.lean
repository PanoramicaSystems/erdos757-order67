module

public import AtMostBridge

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Section 7. Each arm missing the two leaf partners gives a bridge.
-/

@[expose] public section

open E757
namespace PA757.AtMost

variable {α : Type*} [DecidableEq α] {K F : System α} {M : ℕ}
  {v a b d r s x y i : α} {e f g : Finset α}

theorem pendant_available (ha : InA F) (he : ({d,r,s} : Finset α) ∈ F)
    (dr : deg F r = 1) (ds : deg F s = 1) : Available F d := by
  obtain ⟨T,hT,-⟩ := exists_tauSet ha.edges_nonempty
  obtain ⟨t,ht⟩ := hT.1 _ he
  obtain ⟨ht,htT⟩ := Finset.mem_inter.mp ht
  have hsub : ∀ e ∈ F, t ∈ e → d ∈ e := by
    intro e he' ht'
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact ht'
    · rw [leaf_only dr he (by simp) he' ht']; simp
    rw [leaf_only ds he (by simp) he' ht']; simp
  have hc : IsTransversal F (insert d (T.erase t)) := by
    intro e he'
    obtain ⟨y,hy⟩ := hT.1 _ he'
    obtain ⟨hye,hyt⟩ := Finset.mem_inter.mp hy
    by_cases h : y = t
    · exact ⟨d,Finset.mem_inter.mpr ⟨hsub e he' (h ▸ hye),by simp⟩⟩
    exact ⟨y,Finset.mem_inter.mpr ⟨hye,Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨h,hyt⟩)⟩⟩
  refine ⟨_,⟨hc,le_antisymm ?_ (tau_le_card hc)⟩,by simp⟩
  exact (Finset.card_insert_le _ _).trans
    ((Finset.card_erase_add_one htT).trans hT.2).le

namespace Exit

variable (h : Exit K F v a b d r s f g M)

include h in
theorem hd : d ∈ verts F := mem_verts_of_mem h.edge (by simp)

include h in
theorem d1 : deg F d = 1 :=
  le_antisymm ((PA757.deg_mono h.u.cut.sub.1 d).trans h.dd.le) (one_le_deg h.hd)

include h in
theorem no_d : d ∉ verts (K \ F) := by
  rw [← deg_mem_iff]
  have ht := deg_split h.u.cut.sub.1 d
  rw [h.dd,h.d1] at ht
  omega

include h in
theorem outside (hx : x ∈ verts F) : x ∉ ({v,a,b} : Finset α) :=
  fun hm => (Finset.mem_sdiff.mp (h.u.cut.gone hm)).2 hx

include h in
theorem terminals (he : e ∈ K \ F) (hi : i ∈ e) (hi0 : i ∈ ({v,a,b} : Finset α))
    (hne : e ≠ {v,a,b}) :
    ∃ p q, e = {i,p,q} ∧ p ≠ q ∧ p ∈ verts F ∧ q ∈ verts F := by
  have heK := (Finset.mem_sdiff.mp he).1
  have aux : ∀ t ∈ e, i ≠ t → t ∈ verts F := by
    intro t ht hn
    apply h.u.survives (mem_verts_of_mem heK ht)
    intro hh
    exact hne (eq_of_two_common h.u.arms.allowed.inA.1 heK h.u.arms.edge hn hi ht hi0 hh)
  obtain ⟨p,q,ip,iq,pq,eq⟩ := exists_eq_triple (h.u.arms.allowed.inA.1.card3 e heK) hi
  exact ⟨p,q,eq,pq,aux p (by rw [eq];simp) ip,aux q (by rw [eq];simp) iq⟩

include h in
theorem extra (x y : α) : ∃ z ∈ verts F, z ≠ d ∧ z ≠ x ∧ z ≠ y ∧ 0 < remark K F 0 z := by
  have n := h.u.cut.contacts h.u.arms.allowed.inA
  rw [h.u.gone,Finset.sdiff_self,Finset.card_empty,Nat.add_zero] at n
  have hn : ¬ anchors F (remark K F 0) ⊆ ({x,y} : Finset α) := by
    intro sub
    have hx := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_singleton] at hx
    omega
  obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp hn
  obtain ⟨hz,mz⟩ := mem_anchors.mp hz
  simp only [Finset.mem_insert, Finset.mem_singleton,not_or] at hz'
  refine ⟨z,hz,?_,hz'.1,hz'.2,mz⟩
  intro zd
  rw [remark_apply hz, Pi.zero_apply, Nat.zero_add,deg_mem_iff] at mz
  exact h.no_d (zd ▸ mz)

include h in
theorem low (hx : x ∈ verts F) (mx : 0 < remark K F 0 x) : deg F x ≤ 2 := by
  have hcut := deg_split h.u.cut.sub.1 x
  have h3 := h.u.arms.allowed.subcubic x
  rw [remark_apply hx,Pi.zero_apply,Nat.zero_add] at mx
  omega

include h in
theorem drF : deg F r ≤ 2 := (PA757.deg_mono h.u.cut.sub.1 r).trans h.dr

include h in
theorem dsF : deg F s ≤ 2 := (PA757.deg_mono h.u.cut.sub.1 s).trans h.ds

include h in
theorem bridge (he : e ∈ K \ F) (hi : i ∈ e) (hi0 : i ∈ ({v,a,b} : Finset α))
    (hne : e ≠ {v,a,b}) (hr : r ∉ e) (hs : s ∉ e) :
    ∃ x ∈ e, Bridge F d r s x := by
  obtain ⟨p,q,eq,pq,hp,hq⟩ := h.terminals he hi hi0 hne
  have hpe : p ∈ e := by rw [eq];simp
  have hqe : q ∈ e := by rw [eq];simp
  have mp := Core.marked hp he hpe
  have mq := Core.marked hq he hqe
  have nd : d ∉ e := fun hd => h.no_d (mem_verts_of_mem he hd)
  have dp : d ≠ p := fun eq => nd (eq.symm ▸ hpe)
  have dq : d ≠ q := fun eq => nd (eq.symm ▸ hqe)
  obtain ⟨z,hz,zd,zp,zq,mz⟩ := h.extra p q
  have sep : ∀ u ∈ F, (p ∈ u → q ∉ u) ∧ (d ∈ u → p ∉ u ∧ q ∉ u) := by
    intro u hu
    constructor
    · intro pu qu
      have h' := eq_of_two_common h.u.arms.allowed.inA.1 (Finset.mem_sdiff.mp he).1
        (h.u.cut.sub.1 hu) pq hpe hqe pu qu
      exact (Finset.mem_sdiff.mp he).2 (h'.symm ▸ hu)
    intro du
    rw [leaf_only h.d1 h.edge (by simp) hu du]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨⟨dp.symm,fun eq => hr (eq ▸ hpe),fun eq => hs (eq ▸ hpe)⟩,
      ⟨dq.symm,fun eq => hr (eq ▸ hqe),fun eq => hs (eq ▸ hqe)⟩⟩
  have hn := add_leaf_forces h.u.arms.earlier h.u.allowed h.u.conn h.u.enough
    (by have := h.u.count; omega) h.u.excess h.hd h.d1 h.bad hp hq pq dp dq
    mp mq (h.low hp mp) (h.low hq mq) (h.u.cut.bad p (mem_anchors.mpr ⟨hp,mp⟩))
    (h.u.cut.bad q (mem_anchors.mpr ⟨hq,mq⟩)) hz zd zp zq mz sep
  obtain ⟨x,hx,hb⟩ := bridge_of_copy h.u.allowed.inA h.edge h.d1 h.drF h.dsF pq hn
  exact ⟨x,hx.elim (fun eq => eq.symm ▸ hpe) (fun eq => eq.symm ▸ hqe),hb⟩

end Exit
end PA757.AtMost
