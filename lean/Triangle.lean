import BadTwo
/- The incompatible-triple lemma, Local §4. Uses CutFree.internal_link
   from the supplied TripleEdge. Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F C : sys} {b : ℝ → ℕ} {e f : link} {x y z p q r : ℝ} {M j : ℕ}

theorem lost_mark (he : e ∈ H) (hx : x ∈ e) (hy : y ∈ e)
    (hv : y ∈ verts (del H {x})) : 0 < remark H (del H {x}) 0 y := by
  rw [remark_apply hv,Pi.zero_apply,Nat.zero_add]
  exact one_le_deg (mem_verts_of_mem (Cross.mem_removed he hx) hy)

theorem Light.leaf_common (l : Light M j) (he : Prior M) (a : Allowed H) (c : CutFree H)
    (m : H.card + 2 < M) (n : H.card + 2 < j) (v : val H ≤ 106) (many : H.card ≠ 1)
    (ht : ({r,p,q}:link) ∈ H) (dr : deg H r ≤ 2)
    (ip : Incomp H r p) (iq : Incomp H r q) : deg H r = 1 := by
  obtain ⟨rp,rq,pq⟩ := triple_ne a.inA.1 ht
  have hr := mem_verts_of_mem ht (show r ∈ _ by simp)
  have dh := one_le_deg hr
  by_contra h
  have dr2 : deg H r = 2 := by omega
  have av := he.all_free a c (by omega) (by omega) _ hr
  have np := av.forces_absence a.inA ip
  have nq := av.forces_absence a.inA iq
  have hs := del_strict hr
  have ag := a.mono hs.1
  have sg := c.remark hs
  have m' := card_eq_card_del_add_deg H r
  have h0 := cost_one a.inA hr 0
  simp only [Pi.zero_apply,Nat.cast_zero] at h0
  have hv : cost H 0 + 90 ≤ 106 := v
  have h1 := (tau_del_bounds a.inA {r}).2
  rw [Finset.card_singleton] at h1
  have upper : cost (del H {r}) (remark H (del H {r}) 0) +
      205*(isolates H {r}).card ≤ 423 := by omega
  have iso : (isolates H {r}).card = 0 := by
    by_contra hi
    have leaf : ∀ y ∈ ({r,p,q}:link), r ≠ y → ¬ Available (del H {r}) y → deg H y = 1 := by
      intro y hy hn ny
      have := Cross.incident_deg a.inA ht (by simp) hy hn
      by_contra n
      have hv : y ∈ verts (del H {r}) := mem_verts_of_deg_pos (by omega)
      exact ny (he.anchor ag sg (by omega) (by omega) hv (lost_mark ht (by simp) hy hv))
    apply many
    rw [c.double_leaf a.inA ht (by simp) (by simp) pq (leaf p (by simp) rp np)
      (leaf q (by simp) rq nq),Finset.card_singleton]
  have hp := survives_delete (mem_verts_of_mem ht (by simp)) rp iso
  have hq := survives_delete (mem_verts_of_mem ht (by simp)) rq iso
  have bp := lost_mark ht (by simp) (by simp) hp
  have bq := lost_mark ht (by simp) (by simp) hq
  have lg := (low_zero H).remarkable a hs.1
  obtain ⟨C,hc,hcp,hcq,w,_⟩ := (l.bad_two he ag sg lg (by omega) (by omega)
    hp hq pq bp bq np nq).2 (by omega)
  have co := connected_of_ncomp ag.inA (c.internal_link a.inA dr2 ht hc hcp hcq)
  have eq := co.eq_of_closed (isClosedIn_of_mem_comps hc) (nonempty_of_mem_comps hc)
  rw [eq] at w
  have hw := weight_del_exact a.inA hr 0 iso
  rw [Pi.zero_apply,wz] at hw
  omega

theorem Light.edge_triple (l : Light M j) (he : Prior M) (a : Allowed H) (c : CutFree H)
    (m : H.card + 2 < M) (n : H.card + 2 < j) (v : val H ≤ 106)
    (ht : ({r,p,q}:link) ∈ H) (dr : deg H r ≤ 2) (dp : deg H p ≤ 2)
    (ip : Incomp H r p) (iq : Incomp H r q) (ipq : Incomp H p q) : H.card = 1 := by
  by_contra h
  have he' : ({p,r,q}:link) ∈ H := mem_of_perm ht (fun _ => or_left_comm)
  have dr' := l.leaf_common he a c m n v h ht dr ip iq
  have dp' := l.leaf_common he a c m n v h he' dp ip.symm ipq
  apply h
  rw [c.double_leaf a.inA ht (by simp) (by simp) (triple_ne a.inA.1 ht).1 dr' dp',
    Finset.card_singleton]

theorem Light.incomp_three (l : Light M j) (he : Prior M) (a : Allowed H) (c : CutFree H)
    (m : H.card + 2 < M) (n : H.card + 2 < j) (v : val H ≤ 83)
    (hr : r ∈ verts H) (hp : p ∈ verts H) (hq : q ∈ verts H)
    (dr : deg H r ≤ 2) (dp : deg H p ≤ 2) (dq : deg H q ≤ 2)
    (ip : Incomp H r p) (iq : Incomp H r q) (ipq : Incomp H p q) : H.card = 1 := by
  have av := he.all_free a c (by omega) (by omega)
  have rp := (av r hr).ne_of_incomp ip
  have rq := (av r hr).ne_of_incomp iq
  have pq := (av p hp).ne_of_incomp ipq
  have adj : ∀ {z x y}, z ∈ verts H → x ∈ verts H → y ∈ verts H →
      deg H z ≤ 2 → deg H x ≤ 2 → deg H y ≤ 2 → x ≠ y →
      Incomp H z x → Incomp H z y → (adjGraph H).Adj x y := by
    intro z x y hz hx hy dz dx dy xy ix iy
    by_contra hn
    exact l.simple a c (by omega) n v ⟨hz,hx,hy,dz,dx,dy,(av _ hz).ne_of_incomp ix,
      (av _ hz).ne_of_incomp iy,xy,hn,ix,iy⟩
  obtain ⟨_,e,he',hre,hpe⟩ := adj_iff_incident.mp (adj hq hr hp dq dr dp rp iq.symm ipq.symm)
  obtain ⟨_,f,hf,hrf,hqf⟩ := adj_iff_incident.mp (adj hp hr hq dp dr dq rq ip.symm ipq)
  obtain ⟨_,g,hg,hpg,hqg⟩ := adj_iff_incident.mp (adj hr hp hq dr dp dq pq ip iq)
  by_cases ht : ({r,p,q}:link) ∈ H
  · exact l.edge_triple he a c m n (by omega) ht dr dp ip iq ipq
  have hreq : q ∉ e := by
    intro hqe
    apply ht
    rw [tri_eq_of_subset (a.inA.1.card3 _ he') hre hpe hqe rp rq pq]
    exact he'
  have hef : e ≠ f := fun eq => hreq (eq.symm ▸ hqf)
  have heg : e ≠ g := fun eq => hreq (eq.symm ▸ hqg)
  have hfg : f ≠ g := by
    intro eq
    apply ht
    rw [tri_eq_of_subset (a.inA.1.card3 _ hf) hrf (eq.symm ▸ hpg) hqf rp rq pq]
    exact hf
  have hi := two_edges_isolated dq hf hg hqf hqg hfg hrf hpg rq.symm pq.symm
  have hc := Finset.card_pos.mpr (show (isolates H {r,p}).Nonempty from ⟨q,hi⟩)
  have := two_le_deg he' hf hre hrf hef
  have := two_le_deg he' hg hpe hpg heg
  have := (Narrow.pair (show Share H r p from ⟨e,he',hre,hpe⟩)).incomp a.inA hr hp rp ip
  have := deleted he a c (by omega) (pair_subset hr hp) (by simp)
  omega

#print axioms Light.edge_triple
#print axioms Light.incomp_three
end PA757.Review.Psi
