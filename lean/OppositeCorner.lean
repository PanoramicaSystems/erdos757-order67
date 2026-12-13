module

public import OppositeLeaf
public import Crossed
public import LowCubic
public import Expensive

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Section 7. A low point with two incompatible low partners at U ≤ 2.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H : System α} {x y p q r z : α}
    {e f : Finset α} {M L : ℕ}

/-- An incompatible point cannot occur after deletion of an available point. -/
theorem Available.forces_absence (hav : Available H x) (ha : InA H) (hi : Incomp H x y) :
    ¬ Available (del H {x}) y := by
  rintro ⟨T,hT,hy⟩
  have h := transversal_del_extend hT.1
  refine hi _ ⟨h,le_antisymm ?_ (tau_le_card h)⟩
    ⟨Finset.mem_union_left _ (by simp),Finset.mem_union_right _ hy⟩
  have hu := Finset.card_union_le ({x} : Finset α) T
  rw [Finset.card_singleton,hT.2] at hu
  rw [(available_iff ha).mp hav]
  omega

/-- Common assumptions in the two components of the crossing. -/
structure LowSide (H : System α) (M L : ℕ) : Prop where
  earlier : Earlier α M
  low : Low α M L
  tools : SmallTools α M L
  allowed : Allowed H
  free : CutFree H
  order : H.card + 4 ≤ M
  size : H.card < L
  value : U H ≤ 2

namespace LowSide

variable (h : LowSide H M L)

include h in
theorem adj (hx : x ∈ verts H) (hy : y ∈ verts H)
    (dx : deg H x ≤ 2) (dy : deg H y ≤ 2) (hi : Incomp H x y) :
    (adjGraph H).Adj x y :=
  h.tools.adj h.allowed h.free (by have := h.order; omega) h.size h.value hx hy dx dy hi

include h in
theorem unaffected (hx : 2 ≤ deg H x) (hy : 2 ≤ deg H y) (hi : Incomp H x y) :
    (isolates H {x,y}).card = 0 := by
  have hm := h.order
  have hu := h.value
  have hxH := mem_verts_of_deg_pos (show 0 < deg H x by omega)
  have hyH := mem_verts_of_deg_pos (show 0 < deg H y by omega)
  have hn := (h.earlier.available_of_U h.allowed h.free (by omega)
    (by omega) hxH).ne_of_incomp hi
  obtain ⟨h0,h1,h2⟩ := h.earlier.pair_del h.allowed h.free (by omega) hxH hyH hn hi
  have h3 := pair_loss_le h.allowed.inA hn
  omega

include h in
theorem triangle [Infinite α] (hr : r ∈ verts H) (hp : p ∈ verts H) (hq : q ∈ verts H)
    (dr : deg H r ≤ 2) (dp : deg H p ≤ 2) (dq : deg H q ≤ 2) (hne : p ≠ q)
    (ip : Incomp H r p) (iq : Incomp H r q) : ({r,p,q} : Finset α) ∈ H := by
  obtain ⟨rp,e,he,hre,hpe⟩ := adj_iff_incident.mp (h.adj hr hp dr dp ip)
  obtain ⟨rq,f,hf,hrf,hqf⟩ := adj_iff_incident.mp (h.adj hr hq dr dq iq)
  have hpq : (adjGraph H).Adj p q := by
    by_contra hn
    exact h.earlier.noFork h.allowed h.free h.value (by have := h.order; omega)
      ⟨hr,hp,hq,dr,dp,dq,rp,rq,hne,hn,ip,iq⟩
  obtain ⟨_,g,hg,hpg,hqg⟩ := adj_iff_incident.mp hpq
  by_contra hn
  have hreq : q ∉ e := by
    intro hqe
    apply hn
    rw [tri_eq_of_subset (h.allowed.inA.1.card3 _ he) hre hpe hqe rp rq hne]
    exact he
  have hef : e ≠ f := fun eq => hreq (eq.symm ▸ hqf)
  have heg : e ≠ g := fun eq => hreq (eq.symm ▸ hqg)
  have hfg : f ≠ g := by
    intro eq
    apply hn
    rw [tri_eq_of_subset (h.allowed.inA.1.card3 _ hf) hrf (eq.symm ▸ hpg) hqf rp rq hne]
    exact hf
  have hi := two_edges_isolated dq hf hg hqf hqg hfg hrf hpg rq.symm hne.symm
  have hc := Finset.card_pos.mpr (show (isolates H {r,p}).Nonempty from ⟨q,hi⟩)
  exact (Nat.ne_of_gt hc) (h.unaffected (two_le_deg he hf hre hrf hef)
    (two_le_deg he hg hpe hpg heg) ip)

include h in
theorem centre [Infinite α] (he : ({r,p,q} : Finset α) ∈ H)
    (dr : deg H r ≤ 2) (ip : Incomp H r p) (iq : Incomp H r q) : deg H r = 1 := by
  obtain ⟨rp,rq,pq⟩ := triple_ne h.allowed.inA.1 he
  have hr := mem_verts_of_mem he (show r ∈ _ by simp)
  have hpos := one_le_deg hr
  by_contra hn
  have dr2 : deg H r = 2 := by omega
  have hm := h.order
  have hl := h.size
  have hu := h.value
  have hav := h.earlier.available_of_U h.allowed h.free (by omega) (by omega) hr
  have np := hav.forces_absence h.allowed.inA ip
  have nq := hav.forces_absence h.allowed.inA iq
  have dp := Cross.incident_deg h.allowed.inA he (by simp) (by simp) rp
  have dq := Cross.incident_deg h.allowed.inA he (by simp) (by simp) rq
  have mf := card_eq_card_del_add_deg H r
  have ha := h.allowed.mono (del_subset H {r})
  have hs := h.free.remark (del_strict hr)
  obtain ⟨h0,h1,h2⟩ := h.earlier.one_del h.allowed h.free (by omega) hr
  have notboth : ¬(deg H p = 1 ∧ deg H q = 1) := by
    rintro ⟨hp,hq⟩
    have hh := h.free.double_leaf h.allowed.inA he (by simp) (by simp) pq hp hq
    have hc := Finset.card_filter_le H (r ∈ ·)
    change deg H r ≤ H.card at hc
    rw [hh,Finset.card_singleton] at hc
    rw [hh] at dr2
    omega
  have enough : 10 < Excess (del H {r}) (remark H (del H {r}) 0) := by
    by_contra! hle
    have bp : deg H p = 1 := by
      by_contra hne
      exact np (h.earlier.available_global ha hs (by omega) hle
        (mem_verts_of_deg_pos (by omega)))
    exact nq (h.earlier.available_global ha hs (by omega) hle
      (mem_verts_of_deg_pos (by omega)))
  have hsrv : ∀ t ∈ ({r,p,q} : Finset α), t ≠ r → t ∈ verts (del H {r}) := by
    intro t ht tn
    by_contra hno
    have hi : t ∈ isolates H {r} := Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨mem_verts_of_mem he ht,hno⟩,by simp [tn]⟩
    have := Finset.card_pos.mpr (show (isolates H {r}).Nonempty from ⟨t,hi⟩)
    omega
  have hp := hsrv p (by simp) rp.symm
  have hq := hsrv q (by simp) rq.symm
  have hmark : ∀ t ∈ ({r,p,q} : Finset α), t ∈ verts (del H {r}) →
      0 < remark H (del H {r}) 0 t := by
    intro t ht hft
    rw [remark_apply hft, Pi.zero_apply,Nat.zero_add]
    exact one_le_deg (mem_verts_of_mem (Cross.mem_removed he (by simp)) ht)
  have hdp := h.allowed.subcubic p
  have hdq := h.allowed.subcubic q
  have hcost := Low.expensive h.low h.earlier ha hs (by omega) (by omega) hp hq pq
    (hmark p (by simp) hp) (hmark q (by simp) hq) (by omega) (by omega) np nq
  omega

include h in
theorem corner (hne : H.card ≠ 1) (he : e ∈ H) (hr : r ∈ e) (hp : p ∈ e)
    (hrp : r ≠ p) (dr : deg H r = 1) (dp : deg H p ≤ 2) : deg H p = 2 := by
  have hpos := one_le_deg (mem_verts_of_mem he hp)
  by_contra hn
  apply hne
  rw [h.free.double_leaf h.allowed.inA he hr hp hrp dr (by omega),Finset.card_singleton]

include h in
theorem outside (hne : H.card ≠ 1) (he : e ∈ H) (hr : r ∈ e) (hp : p ∈ e)
    (hrp : r ≠ p) (dr : deg H r = 1) (dp : deg H p ≤ 2)
    (hz : z ∈ verts H) (dz : deg H z ≤ 2) (hnz : z ∉ e) : ¬ Incomp H p z := by
  intro hi
  have hpH := mem_verts_of_mem he hp
  have d2 := h.corner hne he hr hp hrp dr dp
  obtain ⟨_,f,hf,hpf,hzf⟩ := adj_iff_incident.mp (h.adj hpH hz dp dz hi)
  have hef : e ≠ f := fun eq => hnz (eq.symm ▸ hzf)
  have hlz : deg H z ≠ 1 := by
    intro h1
    have hm := h.order
    have hu := h.value
    exact Finset.disjoint_left.mp (h.earlier.support_separated h.allowed h.free (by omega)
      (by omega) he hf hef hr hzf dr h1) hp hpf
  have rz : r ≠ z := fun eq => hnz (eq ▸ hr)
  have hx : r ∈ isolates H {p,z} := by
    apply isolated_of_meets (mem_verts_of_mem he hr) (by simp [hrp,rz])
    intro g hg hrg
    rw [leaf_only dr he hr hg hrg]
    exact ⟨p, Finset.mem_inter.mpr ⟨hp,by simp⟩⟩
  have hpos := one_le_deg hz
  have hcard := Finset.card_pos.mpr (show (isolates H {p,z}).Nonempty from ⟨r,hx⟩)
  exact (Nat.ne_of_gt hcard) (h.unaffected d2.ge (by omega) hi)

end LowSide
end PA757
