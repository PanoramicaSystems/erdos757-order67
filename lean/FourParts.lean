module

public import FourSplit
public import OppositeCorner

/-!
Pan Arabica Systems, private, 12 December 2026.
The replacement has two components. Their distinguished points live in
opposite components and forbid all the other marks in common minima.
-/
@[expose] public section
open E757
namespace PA757.Four
variable {α : Type*} [DecidableEq α] {R L D B C : System α} {I : Finset α}
    {i j p q x : α} {M : ℕ}

structure Parts (R L D B : System α) (I : Finset α) (i j p q : α) (M : ℕ)
    : Prop extends Replacement R L I i j p q M where
  low_one : Low α M (M+1)
  tools : SmallTools α M (M+1)
  pair : comps L = {D,B}
  distinct : D ≠ B
  inD : ({i,j,q} : Finset α) ∈ D

theorem Replacement.parts (h : Replacement R L I i j p q M)
    (hl : Low α M (M+1)) (ht : SmallTools α M (M+1)) :
    ∃ D B, Parts R L D B I i j p q M := by
  have hx := h.two hl
  rw [ncomp_eq_card_comps] at hx
  obtain ⟨D,B,hne,heq⟩ := Finset.card_eq_two.mp hx
  have hp := biUnion_comps h.allowed.inA.edges_nonempty
  rw [heq] at hp
  have hm : ({i,j,q} : Finset α) ∈ D ∪ B := by
    have he := h.edge
    rw [← hp] at he
    simpa using he
  rcases Finset.mem_union.mp hm with hD|hB
  · exact ⟨D,B,h,hl,ht,heq,hne,hD⟩
  · exact ⟨B,D,h,hl,ht,heq.trans (Finset.pair_comm _ _),hne.symm,hB⟩

namespace Parts
variable (h : Parts R L D B I i j p q M)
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
  exact hn ((h.residue.connected.eq_of_closed hc
    (nonempty_of_mem_comps h.hb)).symm ▸ h.inR)

theorem tau_split : tau L = tau D + tau B := by
  have ht := tau_eq_sum_comps h.allowed.inA.edges_nonempty
  rwa [h.pair,Finset.sum_pair h.distinct] at ht

theorem tau_joint : tau D + tau B = tau R + 1 :=
  h.tau_split.symm.trans h.tau_eq

theorem union {X Y : Finset α} (hx : IsTauSet D X) (hy : IsTauSet B Y) :
    IsTauSet L (X ∪ Y) := by
  have ht := transversal_union hx.1 hy.1
  rw [h.split] at ht
  exact ⟨ht,le_antisymm ((Finset.card_union_le _ _).trans
    (by rw [hx.2,hy.2,h.tau_split])) (tau_le_card ht)⟩

theorem size_for (hc : C ∈ comps L) : C.card + 6 ≤ M :=
  (Nat.add_le_add_right (Finset.card_le_card (isClosedIn_of_mem_comps hc).1) _).trans h.size

theorem suff (hc : C ∈ comps L) : Sufficient C (pins (verts C ∩ insert p I)) := by
  apply remark_pins (h.sufficient.component hc)
  intro x hx hm
  rw [restrictMarks_apply hx] at hm
  exact pins_pos.mp hm

theorem excess_for (hc : C ∈ comps L) : Excess C (pins (insert p I)) ≤ 4 := by
  have hb := h.residue.earlier.component_budget h.allowed h.sufficient
    (by have := h.size; omega) hc
  have he := h.excess
  rw [h.two h.low_one] at he
  omega

theorem available (hc : C ∈ comps L) (hx : x ∈ verts C) : Available C x :=
  h.residue.earlier.available_of_excess (h.allowed.component hc)
    (connected_component h.allowed.inA hc) (h.sufficient.component hc)
    (by have := h.size_for hc; omega)
    (by rw [Excess_restrictMarks]; have := h.excess_for hc; omega) hx

theorem no_both_d (hx : x ∈ I) : Incomp D q x := by
  obtain ⟨Y,hy,hyp⟩ := h.available h.hb h.inp
  rintro X hx' ⟨hxq,hxt⟩
  exact h.cannot (h.union hx' hy) (Finset.mem_union_right _ hyp)
    (Finset.mem_union_left _ hxq) hx (Finset.mem_union_left _ hxt)

theorem no_both_b (hx : x ∈ I) : Incomp B p x := by
  obtain ⟨X,hx',hxq⟩ := h.available h.hd h.inq
  rintro Y hy ⟨hyp,hyt⟩
  exact h.cannot (h.union hx' hy) (Finset.mem_union_right _ hyp)
    (Finset.mem_union_left _ hxq) hx (Finset.mem_union_right _ hyt)

theorem low_for (hc : C ∈ comps L) (hx : x ∈ insert p I) : deg C x ≤ 2 :=
  (deg_mono (isClosedIn_of_mem_comps hc).1 x).trans (h.low x hx)

theorem b_free : CutFree B := by
  by_contra hn
  have ha := h.allowed.component h.hb
  have hc := connected_component h.allowed.inA h.hb
  have hs := h.sufficient.component h.hb
  have he : Excess B (restrictMarks B (pins (insert p I))) ≤ 4 := by
    rw [Excess_restrictMarks]
    exact h.excess_for h.hb
  have hm := h.size_for h.hb
  obtain ⟨F,hf⟩ := h.residue.earlier.splits ha hs (by omega) (by omega)
  have hpf : p ∈ verts F := hf.verts_eq.symm ▸ h.inp
  obtain ⟨x,hxb,hx,hno⟩ := hf.separates hn _ (show compOf F p ∈ comps F from
    mem_comps.mpr ⟨p,hpf,rfl⟩)
  have hi : x ∈ I := by
    have hxin := hx
    rw [restrictMarks_apply hxb,pins_pos] at hxin
    exact (Finset.mem_insert.mp hxin).resolve_left
      (fun eq => hno (eq.symm ▸ mem_verts_compOf hpf))
  have hp : 0 < restrictMarks B (pins (insert p I)) p := by simp [h.inp]
  obtain ⟨C,hC,hpc,hxc,-⟩ := h.tools.inheritTerm ha hc hs (by omega) (by omega)
    (by omega) hf h.inp hxb hp hx (h.low_for h.hb (Finset.mem_insert_self _ _))
    (h.low_for h.hb (Finset.mem_insert_of_mem hi)) (h.no_both_b hi)
  rw [vertex_comp_unique hC hpc] at hno
  exact hno hxc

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

theorem b_pos : 0 < U B := by
  by_contra! hn
  obtain ⟨x,hx,hxb⟩ := h.other
  have hl := h.low_one (h.allowed.component h.hb) h.b_free
    (by have := h.size_for h.hb; omega)
  exact prescribe_pair_iff.mp (hl.pair hn h.inp hxb) (h.no_both_b hx)


theorem total : U D + U B ≤ 3 := by
  have hu := sum_U_comps h.allowed.inA
  rw [h.pair,Finset.sum_pair h.distinct] at hu
  have hx := h.value
  rw [h.two h.low_one] at hx
  omega

theorem d_free : CutFree D := by
  have hw := sum_weight_comps h.allowed.inA (pins (insert p I))
  rw [h.pair,Finset.sum_pair h.distinct,h.weight_eq] at hw
  have hb := (h.sufficient.component h.hb).two_le_weight
  rw [ncomp_of_mem_comps h.hb,weight_restrictMarks] at hb
  have hd : weight D (pins (verts D ∩ insert p I)) ≤ 3 := by
    rw [pins_card,←Finset.inter_assoc,Finset.inter_self]
    rw [pins_card] at hw
    omega
  apply marked_leaf_free h.low_one h.residue.earlier (h.allowed.component h.hd)
    (connected_component h.allowed.inA h.hd) (h.suff h.hd)
    (by have := h.size_for h.hd; omega) hd _ h.inD h.q_leaf
    (Finset.mem_inter.mpr ⟨h.iq,Finset.mem_insert_of_mem h.left⟩)
    (Finset.mem_inter.mpr ⟨h.jq,Finset.mem_insert_of_mem h.right⟩)
  rw [Excess_eq,ncomp_of_mem_comps h.hd]
  have := h.b_pos
  have := h.total
  omega

theorem d_pos : 0 < U D := by
  by_contra! hn
  exact (h.low_one (h.allowed.component h.hd) h.d_free
    (by have := h.size_for h.hd; omega)).noLeaf hn q h.q_leaf

theorem d_low : LowSide D M (M+1) := by
  have := h.size_for h.hd
  have := h.total
  have := h.b_pos
  exact ⟨h.residue.earlier,h.low_one,h.tools,h.allowed.component h.hd,h.d_free,
    by omega,by omega,by omega⟩

theorem b_low : LowSide B M (M+1) := by
  have := h.size_for h.hb
  have := h.total
  have := h.d_pos
  exact ⟨h.residue.earlier,h.low_one,h.tools,h.allowed.component h.hb,h.b_free,
    by omega,by omega,by omega⟩


theorem other_side (hx : x ∈ I) (xi : x ≠ i) (xj : x ≠ j) : x ∈ verts B := by
  have hv := h.kept (h.residue.sub hx)
  rw [←h.split,verts_union] at hv
  apply (Finset.mem_union.mp hv).resolve_left
  intro hxd
  have ha := h.d_low.adj h.inq hxd (by rw [h.q_leaf]; decide)
    (h.low_for h.hd (Finset.mem_insert_of_mem hx)) (h.no_both_d hx)
  obtain ⟨hqx,e,he,hqe,hxe⟩ := adj_iff_incident.mp ha
  rw [leaf_only h.q_leaf h.inD (by simp) he hqe] at hxe
  simp [xi,xj,hqx.symm] at hxe

theorem support [Infinite α] {a b : α} (ha : a ∈ I) (hb : b ∈ I)
    (ai : a ≠ i) (aj : a ≠ j) (bi : b ≠ i) (bj : b ≠ j) (ab : a ≠ b) :
    ({p,a,b} : Finset α) ∈ B ∧ deg B p = 1 := by
  have hp : deg B p ≤ 2 := h.low_for h.hb (Finset.mem_insert_self _ _)
  have he := h.b_low.triangle h.inp (h.other_side ha ai aj) (h.other_side hb bi bj)
    hp (h.low_for h.hb (Finset.mem_insert_of_mem ha))
    (h.low_for h.hb (Finset.mem_insert_of_mem hb)) ab (h.no_both_b ha) (h.no_both_b hb)
  exact ⟨he,h.b_low.centre he hp (h.no_both_b ha) (h.no_both_b hb)⟩

end Parts
end PA757.Four
