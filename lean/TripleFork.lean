module

public import TripleEdge

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Section 5. Separate leaf supports at U ≤ 5. If the point opposite a
nonadjacent incompatible pair is not a leaf, the cubic-corner argument
forces the pair's deletion to isolate it.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H : System α}
    {p q z y w : α} {e f : Finset α} {M : ℕ}

namespace TripleSetup

variable (h : TripleSetup H M)
include h

theorem link_survives (he : e ∈ H \ del H {z}) : (e ∩ verts (del H {z})).Nonempty := by
  have hze := Cross.removed_mem he
  have heH := (Finset.mem_sdiff.mp he).1
  obtain ⟨a,b,za,zb,ab,heq⟩ := exists_eq_triple (h.allowed.inA.1.card3 _ heH) hze
  have ha : a ∈ e := by rw [heq]; simp
  have hb : b ∈ e := by rw [heq]; simp
  have da := Cross.incident_deg h.allowed.inA heH hze ha za
  have db := Cross.incident_deg h.allowed.inA heH hze hb zb
  by_cases na : deg H a = 1
  · have nb : deg H b ≠ 1 := h.not_double heH ha hb ab na
    exact ⟨b,Finset.mem_inter.mpr ⟨hb,mem_verts_of_deg_pos (by omega)⟩⟩
  exact ⟨a,Finset.mem_inter.mpr ⟨ha,mem_verts_of_deg_pos (by omega)⟩⟩

theorem separated (hpq : p ≠ q) (dp : deg H p = 1) (dq : deg H q = 1) :
    SepLeaves H p q := by
  intro e he hpe f hf hqf
  have hef : e ≠ f := fun eq => h.not_double he hpe (eq.symm ▸ hqf) hpq dp dq
  apply Finset.disjoint_left.mpr
  intro z hze hzf
  have dz := two_le_deg he hf hze hzf hef
  have np : p ≠ z := by intro h; rw [h] at dp; omega
  have nq : q ≠ z := by intro h; rw [h] at dq; omega
  have hi : 1 < (isolates H {z}).card := Finset.one_lt_card.mpr
    ⟨p,leaf_isolated dp he hpe hze np,q,leaf_isolated dq hf hqf hzf nq,hpq⟩
  have hm := h.order
  have hu := h.value
  have hz := mem_verts_of_mem he hze
  obtain ⟨_,h1,h2⟩ := h.earlier.one_del h.allowed h.free (by omega) hz
  have hf' := del_strict hz
  have m := Finset.card_lt_card hf'
  let D := linkDemands H (del H {z})
  have hD : UsesMarks (del H {z}) (remark H (del H {z}) 0) D := linkDemands_marks _
  have hmD : ∀ t ∈ verts D, 0 < remark H (del H {z}) 0 t := by
    intro t ht
    obtain ⟨P,hP,htP⟩ := in_verts_iff.mp ht
    exact link_marked _ hP htP
  obtain ⟨T,hT,hmeet⟩ := Low.prescribe_zero h.low h.earlier
    (h.allowed.mono hf'.1) (h.free.remark hf') (by omega) (by omega)
    (by omega) hD.onVerts hmD
  have hav := h.earlier.available_of_U h.allowed h.free (by omega) (by omega) hz
  apply hav.not_meet_links h.allowed.inA (Finset.Subset.refl _)
  refine ⟨T,hT,?_⟩
  intro P hP
  obtain ⟨g,hg,rfl⟩ := linkDemands_mem.mp hP
  obtain ⟨t,ht⟩ := h.link_survives hg
  exact ⟨t,Finset.mem_inter.mpr ⟨ht,hmeet (mem_verts_of_mem hP ht)⟩⟩

theorem no_isolate (hf : Fork H z p q) (hi : Incomp H p q)
    (ap : (adjGraph H).Adj z p) (aq : (adjGraph H).Adj z q) : False := by
  obtain ⟨_,e,he,hze,hpe⟩ := adj_iff_incident.mp ap
  obtain ⟨_,f,hf',hzf,hqf⟩ := adj_iff_incident.mp aq
  have hef : e ≠ f := fun h' => hf.nonadj (adj_iff_incident.mpr
    ⟨hf.pq,e,he,hpe,h'.symm ▸ hqf⟩)
  have hiso := two_edges_isolated hf.dz he hf' hze hzf hef hpe hqf hf.zp hf.zq
  have hs := Finset.card_pos.mpr (show (isolates H {p,q}).Nonempty from ⟨z,hiso⟩)
  have hD := pair_loss_nonadj hf.nonadj hf.pq
  have hm := h.order
  have hu := h.value
  obtain ⟨h0,h1,h2⟩ := h.earlier.pair_del h.allowed h.free (by omega) hf.hp hf.hq hf.pq hi
  have hp := one_le_deg hf.hp
  have hq := one_le_deg hf.hq
  exact Finset.disjoint_left.mp
    (h.separated hf.pq (by omega) (by omega) e he hpe f hf' hqf) hze hzf

theorem opposite_leaf [Infinite α] (hf : Fork H z p q) (hi : Incomp H p q) :
    deg H z = 1 := by
  have hz1 := one_le_deg hf.hz
  have hz2 := hf.dz
  by_contra hn
  have dz : deg H z = 2 := by omega
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset (verts H)
  obtain ⟨w,hw⟩ := Infinite.exists_notMem_finset (insert y (verts H))
  have hwH : w ∉ verts H := fun h => hw (Finset.mem_insert_of_mem h)
  have wy : w ≠ y := fun he => hw (Finset.mem_insert.mpr (Or.inl he))
  have zy : z ≠ y := fun he => hy (he ▸ hf.hz)
  let K := insert ({p,q,y} : Finset α) H
  let J := twoEdge H z p q y w
  have hR := hf.grow h.allowed h.free.connected hy hw
  have hwK : w ∉ verts K := by
    rw [show verts K = insert y (verts H) from add_leaf_verts hf.hp hf.hq y]
    exact hw
  have hzk : z ∉ ({p,q,y} : Finset α) := by simp [hf.zp,hf.zq,zy]
  have dj : deg J z = 3 := by
    change deg (insert {y,z,w} K) z = 3
    rw [deg_insert_fresh (fresh_notMem hwK (by simp))]
    dsimp only [K]
    rw [deg_insert_fresh (fresh_notMem hy (by simp))]
    simp [dz,hzk]
  have hm := h.order
  have hu := h.value
  have mo := hR.card
  have uo := hR.potential
  have hcorner := h.tools.cubicCorner hR.allowed (hR.free h.free) (by omega) (by omega)
    (by omega) (show ({y,z,w} : Finset α) ∈ J from Finset.mem_insert_self _ _)
    (by simp) (by simp) (by simp) wy zy hR.leaf dj
  obtain ⟨C,hC,hyC,-,-,-,hside⟩ := hcorner.side
  obtain ⟨e,he,hye⟩ := in_verts_iff.mp hyC
  have hze : z ∉ e := x_not_mem_of_mem_comp hC he
  have heq : e = {p,q,y} := by
    have hJ : e ∈ J := comp_subset hC he
    rcases Finset.mem_insert.mp hJ with rfl|hd
    · exact (hze (by simp)).elim
    exact (Finset.mem_insert.mp hd).resolve_right (fun h => hy (mem_verts_of_mem h hye))
  have hadj : ∀ t ∈ verts H, t ∈ e → z ≠ t → (adjGraph H).Adj z t := by
    intro t ht hte zt
    have ty : t ≠ y := fun hh => hy (hh ▸ ht)
    have tw : t ≠ w := fun hh => hwH (hh ▸ ht)
    obtain ⟨f,hf',htf⟩ := in_verts_iff.mp (hside e he hye t hte ty).1
    have hzf := Cross.removed_mem hf'
    have hfH : f ∈ H := by
      have hfJ : f ∈ J := (Finset.mem_sdiff.mp hf').1
      rcases Finset.mem_insert.mp hfJ with rfl|hfK
      · simp [ty,tw,zt.symm] at htf
      exact (Finset.mem_insert.mp hfK).resolve_left (fun hh => hzk (hh ▸ hzf))
    exact adj_iff_incident.mpr ⟨zt,f,hfH,hzf,htf⟩
  exact h.no_isolate hf hi (hadj p hf.hp (by rw [heq]; simp) hf.zp)
    (hadj q hf.hq (by rw [heq]; simp) hf.zq)

theorem adj_to_nonleaf [Infinite α] (hz : z ∈ verts H) (hp : p ∈ verts H)
    (hq : q ∈ verts H) (zp : z ≠ p) (zq : z ≠ q) (pq : p ≠ q)
    (dz : deg H z ≤ 2) (dp : deg H p ≤ 2) (dq : deg H q ≤ 2)
    (ip : Incomp H z p) (iq : Incomp H z q) (ipq : Incomp H p q)
    (nd : deg H z ≠ 1) : (adjGraph H).Adj z p := by
  have apq : (adjGraph H).Adj p q := by
    by_contra hn
    exact nd (h.opposite_leaf ⟨hz,hp,hq,dz,dp,dq,zp,zq,pq,hn,ip,iq⟩ ipq)
  obtain ⟨_,e,he,hpe,hqe⟩ := adj_iff_incident.mp apq
  by_contra hn
  have d := h.opposite_leaf
    ⟨hq,hz,hp,dq,dz,dp,zq.symm,pq.symm,zp,hn,iq.symm,ipq.symm⟩ ip
  by_cases ha : (adjGraph H).Adj z q
  · obtain ⟨_,f,hf,hzf,hqf⟩ := adj_iff_incident.mp ha
    exact hn (adj_iff_incident.mpr
      ⟨zp,e,he,leaf_only d he hqe hf hqf ▸ hzf,hpe⟩)
  have d' := h.opposite_leaf
    ⟨hp,hz,hq,dp,dz,dq,zp.symm,pq,zq,ha,ip.symm,ipq⟩ iq
  exact h.not_double he hpe hqe pq d' d

theorem leaf [Infinite α] (hz : z ∈ verts H) (hp : p ∈ verts H)
    (hq : q ∈ verts H) (zp : z ≠ p) (zq : z ≠ q) (pq : p ≠ q)
    (dz : deg H z ≤ 2) (dp : deg H p ≤ 2) (dq : deg H q ≤ 2)
    (ip : Incomp H z p) (iq : Incomp H z q) (ipq : Incomp H p q) : deg H z = 1 := by
  by_contra nd
  have apq : (adjGraph H).Adj p q := by
    by_contra hn
    exact nd (h.opposite_leaf ⟨hz,hp,hq,dz,dp,dq,zp,zq,pq,hn,ip,iq⟩ ipq)
  exact h.no_adj_triangle dz dp dq ip iq ipq
    (h.adj_to_nonleaf hz hp hq zp zq pq dz dp dq ip iq ipq nd)
    (h.adj_to_nonleaf hz hq hp zq zp pq.symm dz dq dp iq ip ipq.symm nd) apq

end TripleSetup
end PA757
