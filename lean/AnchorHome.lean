module

public import ColdCore

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Tracking a connected collection of terminal incompatibilities in one final piece.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {A G : System α} {b : α → ℕ}
  {x y p q z : α} {M L : ℕ}

structure AnchorHome (A G : System α) (b : α → ℕ) (M L : ℕ) : Prop where
  sub : G ⊆ A
  allowed : Allowed G
  free : CutFree G
  size : G.card + 3 ≤ M
  order : G.card + 3 ≤ L
  budget : U G + (weight G b : ℤ) - 2 ≤ Excess A b
  low : LowOne G M
  available : ∀ x ∈ verts G, Available G x
  lowdeg : ∀ x ∈ anchors A b, deg G x ≤ 2
  lift : ∀ {x y}, x ∈ verts G → x ∈ anchors A b → y ∈ anchors A b →
    Incomp A x y → y ∈ verts G ∧ Incomp G x y

theorem SmallTools.home (ht : SmallTools α M L) (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed A) (hc : Connected A) (hb : Sufficient A (restrictMarks A b))
    (hm : A.card + 3 ≤ M) (hn : A.card + 3 ≤ L) (hu : Excess A b ≤ 6)
    (hd : ∀ x ∈ anchors A b, deg A x ≤ 2) (hx : x ∈ verts A) :
    ∃ G, AnchorHome A G b M L ∧ x ∈ verts G := by
  have hu' : Excess A (restrictMarks A b) ≤ 6 := by rw [excess_restrict]; exact hu
  obtain ⟨F,hs,hp,hlo⟩ := hl.capacity he ha hb (by omega) (by omega) (by omega)
  let G := compOf F x
  have hxF : x ∈ verts F := hs.verts_eq.symm ▸ hx
  have hG : G ∈ comps F := mem_comps.mpr ⟨x,hxF,rfl⟩
  have hsub := Finset.Subset.trans (isClosedIn_of_mem_comps hG).1 hs.sub
  have hsize := hs.component_card_le hG
  refine ⟨G,⟨hsub,ha.mono hsub,hs.free G hG,by omega,by omega,?_,hlo G hG,?_,
    fun x hx => (PA757.deg_mono hsub x).trans (hd x hx),?_⟩,mem_verts_compOf hxF⟩
  · have hw : weight G b ≤ weight G (remark A F (restrictMarks A b)) := by
      apply weight_mono
      intro v hv
      rw [remark_apply (verts_mono (isClosedIn_of_mem_comps hG).1 hv),
        restrictMarks_apply (verts_mono hsub hv)]
      omega
    have he' := (hp.excess_le hG).trans hs.excess_le
    rw [excess_restrict,Excess_eq,ncomp_of_mem_comps hG] at he'
    omega
  · intro y hy
    exact prescribe_singleton_iff.mp (hp.prescribe G hG _
      (Finset.singleton_subset_iff.mpr hy) (by rw [Finset.card_singleton]; exact pieceCapacity_pos _))
  intro v w hvG hv hw hi
  obtain ⟨hvA,bv⟩ := mem_anchors.mp hv
  obtain ⟨hwA,bw⟩ := mem_anchors.mp hw
  obtain ⟨C,hC,hvC,hwC,hi'⟩ := ht.inheritTerm ha hc hb hm (by omega) hu' hs hvA hwA
    (by rw [restrictMarks_apply hvA]; exact bv)
    (by rw [restrictMarks_apply hwA]; exact bw) (hd v hv) (hd w hw) hi
  have heq := (vertex_comp_unique hC hvC).symm.trans (vertex_comp_unique hG hvG)
  exact heq ▸ (show w ∈ verts C ∧ Incomp C v w from ⟨hwC,hi'⟩)

theorem AnchorHome.incompatible (h : AnchorHome A G b M L)
    (hx : x ∈ verts G) (hy : y ∈ verts G) (hi : Incomp G x y) : 1 ≤ U G := by
  by_contra! hn
  exact prescribe_pair_iff.mp (h.low.pair (by omega) hx hy) hi

theorem AnchorHome.triangle (h : AnchorHome A G b M L)
    (hz : z ∈ verts G) (hp : p ∈ verts G) (hq : q ∈ verts G)
    (ip : Incomp G z p) (iq : Incomp G z q) (ipq : Incomp G p q) : 2 ≤ U G := by
  by_contra! hn
  exact h.low.noTriangle (by omega) h.size hz hp hq ip iq ipq

theorem AnchorHome.fork [Infinite α] (h : AnchorHome A G b M L)
    (hl : Low α M L) (hz : z ∈ verts G) (hp : p ∈ verts G) (hq : q ∈ verts G)
    (az : z ∈ anchors A b) (ap : p ∈ anchors A b) (aq : q ∈ anchors A b)
    (hne : p ≠ q) (hn : ¬ (adjGraph A).Adj p q)
    (ip : Incomp G z p) (iq : Incomp G z q) : 4 ≤ U G := by
  by_contra! hu
  have hsize := h.order
  have hav := h.available z hz
  apply hl.noFork h.allowed h.free (by omega) (by omega) (z := z) (p := p) (q := q)
  refine ⟨hz,hp,hq,h.lowdeg z az,h.lowdeg p ap,h.lowdeg q aq,
    hav.ne_of_incomp ip,hav.ne_of_incomp iq,hne,?_,ip,iq⟩
  intro hadj
  obtain ⟨hne,e,he,hpe,hqe⟩ := adj_iff_incident.mp hadj
  exact hn (adj_iff_incident.mpr ⟨hne,e,h.sub he,hpe,hqe⟩)

end PA757
