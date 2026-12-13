import Collapse
/- The two sides after a disconnected replacement. The incidence
   facts are adapted from PA757.Four.FourParts.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {R L D B C : sys} {I : link} {i j p q x : ℝ} {b : ℝ → ℕ} {M N : ℕ}
structure Divided (R L D B : sys) (I : link) (i j p q : ℝ) (b : ℝ → ℕ)
    : Prop extends Change R L I i j p q b where
  pair : comps L = {D,B}
  distinct : D ≠ B
  inD : ({i,j,q} : link) ∈ D

theorem Change.parts (h : Change R L I i j p q b)
    (nt : ¬ Connected L) (h4 : I.card ≤ 4) :
    ∃ D B, Divided R L D B I i j p q b := by
  have hne : 1 ≤ ncomp L := one_le_ncomp h.allowed.inA.edges_nonempty ⟨_,h.edge⟩
  have hc : ncomp L ≠ 1 := fun hh => nt (connected_of_ncomp h.allowed.inA hh)
  have hw := h.sufficient.two_le_weight
  rw [h.weight_eq] at hw
  have hx : ncomp L = 2 := by omega
  rw [ncomp_eq_card_comps] at hx
  obtain ⟨D,B,hne,heq⟩ := Finset.card_eq_two.mp hx
  have hp := biUnion_comps h.allowed.inA.edges_nonempty
  rw [heq] at hp
  have hm : ({i,j,q} : link) ∈ D ∪ B := by
    have he := h.edge
    rw [← hp] at he
    simpa using he
  rcases Finset.mem_union.mp hm with hD|hB
  · exact ⟨D,B,h,heq,hne,hD⟩
  · exact ⟨B,D,h,heq.trans (Finset.pair_comm _ _),hne.symm,hB⟩

namespace Divided
variable (h : Divided R L D B I i j p q b)
include h

theorem hd : D ∈ comps L := by rw [h.pair]; simp
theorem hb : B ∈ comps L := by rw [h.pair]; simp

theorem split : D ∪ B = L := by
  have hp := biUnion_comps h.allowed.inA.edges_nonempty
  rw [h.pair] at hp
  simpa using hp

theorem disjoint : Disjoint (verts D) (verts B) :=
  disjoint_verts_of_comps h.hd h.hb h.distinct

theorem iq : i ∈ verts D := mem_verts_of_mem h.inD (by simp)
theorem jq : j ∈ verts D := mem_verts_of_mem h.inD (by simp)
theorem inq : q ∈ verts D := mem_verts_of_mem h.inD (by simp)

theorem q_leaf : deg D q = 1 := (component_deg h.hd h.inq).trans h.leaf

theorem b_sub : B ⊆ R := by
  intro e he
  have hn : e ≠ {i,j,q} := fun eq => Finset.disjoint_left.mp h.disjoint h.inq
    (mem_verts_of_mem he (by simp [eq]))
  exact Finset.mem_of_mem_erase (h.fromR ((isClosedIn_of_mem_comps h.hb).1 he) hn)

theorem inp : p ∈ verts B := by
  by_contra hn
  have hc : IsClosedIn R B := by
    refine ⟨h.b_sub,?_⟩
    intro e he hmeet
    by_cases eq : e = {i,j,p}
    · obtain ⟨x,hxe,hx⟩ := Finset.not_disjoint_iff.mp hmeet
      rw [eq] at hxe
      simp only [Finset.mem_insert,Finset.mem_singleton] at hxe
      rcases hxe with rfl|rfl|rfl
      · exact (Finset.disjoint_left.mp h.disjoint h.iq hx).elim
      · exact (Finset.disjoint_left.mp h.disjoint h.jq hx).elim
      · exact (hn hx).elim
    exact (isClosedIn_of_mem_comps h.hb).2 e (h.survives he eq) hmeet
  exact hn ((h.residue.c.eq_of_closed hc
    (nonempty_of_mem_comps h.hb)).symm ▸ h.inR)

theorem tau_split : tau L = tau D + tau B := by
  have ht := tau_eq_sum_comps h.allowed.inA.edges_nonempty
  rwa [h.pair,Finset.sum_pair h.distinct] at ht

theorem tau_joint : tau D + tau B = tau R + 1 :=
  h.tau_split.symm.trans h.tau_eq

theorem union {X Y : link} (hx : IsTauSet D X) (hy : IsTauSet B Y) :
    IsTauSet L (X ∪ Y) := by
  have ht := transversal_union hx.1 hy.1
  rw [h.split] at ht
  exact ⟨ht,le_antisymm ((Finset.card_union_le _ _).trans
    (by rw [hx.2,hy.2,h.tau_split])) (tau_le_card ht)⟩

theorem low_for (hc : C ∈ comps L) (hx : x ∈ insert p I) : deg C x ≤ 2 :=
  (deg_mono (isClosedIn_of_mem_comps hc).1 x).trans (h.low x hx)

theorem other : ∃ x ∈ I, x ∈ verts B := by
  have hs := (h.sufficient.component h.hb).two_le_marked (nonempty_of_mem_comps h.hb)
  by_contra hn
  rw [show (2 : ℕ) = 1+1 from rfl] at hs
  have hsub : (verts B).filter (fun x => 0 < restrictMarks B (pins (insert p I)) x) ⊆ {p} := by
    intro x hx
    obtain ⟨hv,hx'⟩ := Finset.mem_filter.mp hx
    rw [restrictMarks_apply hv,pins_pos] at hx'
    exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp hx').resolve_right
      fun hi => hn ⟨x,hi,hv⟩)
  have := hs.trans (Finset.card_le_card hsub)
  rw [Finset.card_singleton] at this
  omega

theorem available (he : Prior M) (hm : R.card < M) (hh : cost L (pins (insert p I)) ≤ 204)
    (hc : C ∈ comps L) (hx : x ∈ verts C) : Available C x := by
  have hL := h.card
  have := Finset.card_le_card (isClosedIn_of_mem_comps hc).1
  apply he.avail (h.allowed.component hc) (h.sufficient.component hc) (by omega) _ x hx
  rw [cost_restrict]
  exact (he.budget h.allowed h.sufficient (by omega) hc).trans hh

theorem no_both_d (he : Prior M) (hm : R.card < M) (hh : cost L (pins (insert p I)) ≤ 204)
    (hx : x ∈ I) : Incomp D q x := by
  obtain ⟨Y,hy,hyp⟩ := h.available he hm hh h.hb h.inp
  rintro X hx' ⟨hxq,hxt⟩
  exact h.cannot (h.union hx' hy) (Finset.mem_union_right _ hyp)
    (Finset.mem_union_left _ hxq) hx (Finset.mem_union_left _ hxt)

theorem no_both_b (he : Prior M) (hm : R.card < M) (hh : cost L (pins (insert p I)) ≤ 204)
    (hx : x ∈ I) : Incomp B p x := by
  obtain ⟨X,hx',hxq⟩ := h.available he hm hh h.hd h.inq
  rintro Y hy ⟨hyp,hyt⟩
  exact h.cannot (h.union hx' hy) (Finset.mem_union_right _ hyp)
    (Finset.mem_union_left _ hxq) hx (Finset.mem_union_right _ hyt)

theorem sum :
    val D + val B ≤ cost R b - 495 := by
  have hh := sum_cost h.allowed.inA (pins (insert p I))
  have hw := sum_weight_comps h.allowed.inA (pins (insert p I))
  rw [h.pair,Finset.sum_pair h.distinct,cost_eq D,cost_eq B] at hh
  rw [h.pair,Finset.sum_pair h.distinct,h.weight_eq] at hw
  have := h.cost_bound
  omega

theorem d_list :
    ∃ d, Sufficient D d ∧ LowMarks D d ∧ cost D d = cost D (pins (insert p I)) ∧
      0 < d q ∧ ∀ x ∈ verts D, 0 < d x → x ≠ q → x ∈ I := by
  let U := verts D ∩ insert p I
  let V := insert q (U.erase i)
  have hq : q ∉ U := fun hv => by
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp hv).2 with eq|hi
    · exact h.different eq.symm
    · exact h.away hi rfl
  have hi : i ∈ U := Finset.mem_inter.mpr ⟨h.iq,Finset.mem_insert_of_mem h.left⟩
  have hj : j ∈ V := Finset.mem_insert_of_mem (Finset.mem_erase.mpr
    ⟨h.ne.1.symm,Finset.mem_inter.mpr ⟨h.jq,Finset.mem_insert_of_mem h.right⟩⟩)
  have vs : V ⊆ verts D := Finset.insert_subset_iff.mpr
    ⟨h.inq,(Finset.erase_subset _ _).trans Finset.inter_subset_left⟩
  have vh : ∀ z ∈ V, z ≠ q → z ∈ I := by
    intro z hz zn
    have hu := Finset.mem_of_mem_erase ((Finset.mem_insert.mp hz).resolve_left zn)
    apply (Finset.mem_insert.mp (Finset.mem_inter.mp hu).2).resolve_left
    exact fun eq => Finset.disjoint_left.mp h.disjoint (Finset.mem_inter.mp hu).1 (eq.symm ▸ h.inp)
  have hqV : q ∈ V := Finset.mem_insert_self _ _
  refine ⟨pins V,?_,?_,?_,pins_pos.mpr hqV,fun z _ hz => vh _ (pins_pos.mp hz)⟩
  · refine ⟨fun z hz => pins_zero.mpr (fun h => hz (vs h)),?_⟩
    intro A ha ne
    by_cases hd : ({i,j,q}:link) ∈ A
    · exact Finset.one_lt_card.mpr
        ⟨q,Finset.mem_filter.mpr ⟨mem_verts_of_mem hd (by simp),.inl (pins_pos.mpr hqV)⟩,
          j,Finset.mem_filter.mpr ⟨mem_verts_of_mem hd (by simp),.inl (pins_pos.mpr hj)⟩,h.away h.right⟩
    apply ((h.sufficient.component h.hd).2 _ ha ne).trans (Finset.card_le_card ?_)
    intro z hz
    obtain ⟨zv,zh⟩ := Finset.mem_filter.mp hz
    have zv' := verts_mono ha zv
    refine Finset.mem_filter.mpr ⟨zv,?_⟩
    rcases zh with hz'|hz'
    · rw [restrictMarks_apply zv',pins_pos] at hz'
      by_cases zi : z = i
      · exact .inr (mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨h.inD,hd⟩) (by simp [zi]))
      exact .inl (pins_pos.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨zi,Finset.mem_inter.mpr ⟨zv',hz'⟩⟩)))
    exact .inr hz'
  · intro z _ hz
    by_cases eq : z = q
    · rw [eq,h.q_leaf]
      decide
    exact h.low_for h.hd (Finset.mem_insert_of_mem (vh _ (pins_pos.mp hz) eq))
  · have hn : q ∉ U.erase i := fun h => hq (Finset.mem_of_mem_erase h)
    have hh : V.card = U.card := by
      rw [show V = insert q (U.erase i) from rfl,Finset.card_insert_of_notMem hn,
        Finset.card_erase_add_one hi]
    rw [cost_eq,cost_eq,pins_card,pins_card,Finset.inter_eq_right.mpr vs,hh]

end Divided
#print axioms Divided.d_list
#print axioms Divided.sum
end PA757.Review.Psi
