module

public import ColdInternal

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Two crossing links force either incompatible triangles or a forbidden square.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F A B G : System α} {b : α → ℕ}
  {x y z w : α} {P Q : Finset α} {M L : ℕ}

namespace ColdSides

variable (s : ColdSides H F A B P Q b M L)
include s

theorem cross [Infinite α] : ∃ x ∈ P, x ∈ verts A := by
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr s.reverse.no_internal
  obtain ⟨hx,hxB⟩ := Finset.mem_sdiff.mp hx
  exact ⟨x,hx,(s.first_side hx).resolve_right hxB⟩

theorem force_old [Infinite α] (hx : x ∈ P) (hz : z ∈ anchors A b) :
    Incomp A z x := by
  obtain ⟨y,hy,hyB⟩ := s.reverse.switch.cross
  exact s.old_conflict hz hx hy hyB

theorem cost_two [Infinite α] (hg : AnchorHome A G (remark H F b) M L)
    (hx : x ∈ P) (hxG : x ∈ verts G) (hy : y ∈ Q) (hyG : y ∈ verts G) :
    U G + (weight A b : ℤ) ≤ Excess A (remark H F b) := by
  obtain ⟨v,hv,hvB⟩ := s.reverse.switch.cross
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp s.disj hx (h.symm ▸ hy)
  have hc := s.cost hg (s.lift_old hg hx hxG hv hvB)
    (Finset.insert_subset_iff.mpr ⟨hxG,Finset.singleton_subset_iff.mpr hyG⟩)
    (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hx,
      Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hy)⟩)
  rw [Finset.card_pair hxy] at hc
  omega

theorem opposite_cost [Infinite α] (hz : z ∈ anchors B b) :
    1 + (weight A b : ℤ) ≤ Excess A (remark H F b) ∧
    ((anchors A b).Nonempty → 2 + (weight A b : ℤ) ≤ Excess A (remark H F b)) := by
  obtain ⟨x,hx,hxA⟩ := s.cross
  obtain ⟨y,hy,hyA⟩ := s.switch.cross
  obtain ⟨G,hg,hxG⟩ := s.home hxA
  have ax := s.first_mark hx hxA
  have ay := s.switch.first_mark hy hyA
  obtain ⟨hyG,ixy⟩ := hg.lift hxG ax ay (s.pair_conflict hx hy hz)
  have hcost := s.cost_two hg hx hxG hy hyG
  refine ⟨by have := hg.incompatible hxG hyG ixy; omega,?_⟩
  rintro ⟨w,hw⟩
  have aw := s.old_mark hw
  obtain ⟨hwG,ixw⟩ := hg.lift hxG ax aw (s.force_old hx hw).symm
  have iyw := (hg.lift hyG ay aw (s.switch.force_old hy hw).symm).2
  have := hg.triangle hwG hxG hyG ixw.symm iyw.symm ixy
  omega

theorem square_cost [Infinite α] (hz : z ∈ anchors A b) (hw : w ∈ anchors A b) (hne : z ≠ w) :
    3 + (weight A b : ℤ) ≤ Excess A (remark H F b) := by
  obtain ⟨x,hx,hxA⟩ := s.cross
  obtain ⟨y,hy,hyA⟩ := s.switch.cross
  obtain ⟨G,hg,hxG⟩ := s.home hxA
  have ax := s.first_mark hx hxA
  have ay := s.switch.first_mark hy hyA
  have az := s.old_mark hz
  have aw := s.old_mark hw
  obtain ⟨hzG,ixz⟩ := hg.lift hxG ax az (s.force_old hx hz).symm
  obtain ⟨hwG,ixw⟩ := hg.lift hxG ax aw (s.force_old hx hw).symm
  obtain ⟨hyG,izy⟩ := hg.lift hzG az ay (s.switch.force_old hy hz)
  have iwy := (hg.lift hwG aw ay (s.switch.force_old hy hw)).2
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp s.disj hx (h.symm ▸ hy)
  have hcost := s.cost_two hg hx hxG hy hyG
  by_contra! hn
  exact s.tools.noSquare hg.allowed hg.free hg.size (by have := hg.order; omega)
    (by omega) hne hxy hzG hwG hxG hyG (hg.lowdeg z az) (hg.lowdeg w aw) (hg.lowdeg x ax)
    (hg.lowdeg y ay) ixz.symm izy ixw.symm iwy

theorem no_empty [Infinite α] (h : anchors B b = ∅) : False := by
  obtain ⟨hw,hm⟩ := s.missing_old h
  obtain ⟨z,hz,w,hw',hne⟩ := Finset.one_lt_card.mp hm
  have hA := s.square_cost hz hw' hne
  have hB := (s.reverse.opposite_cost hz).1
  have := s.total
  omega

theorem impossible [Infinite α] : False := by
  rcases (anchors A b).eq_empty_or_nonempty with h|⟨z,hz⟩
  · exact s.reverse.no_empty h
  rcases (anchors B b).eq_empty_or_nonempty with h|⟨w,hw⟩
  · exact s.no_empty h
  have hA := (s.opposite_cost hw).2 ⟨z,hz⟩
  have hB := (s.reverse.opposite_cost hz).2 ⟨w,hw⟩
  have := s.total
  have := s.old_total
  omega

end ColdSides

theorem ColdDrop.impossible [Infinite α] (d : ColdDrop H F b M L)
    (hl : Low α M L) (he : Earlier α M) (ht : SmallTools α M L) : False := by
  have hk := d.exact_two hl he
  rw [ncomp_eq_card_comps] at hk
  obtain ⟨A,B,hAB,hc⟩ := Finset.card_eq_two.mp hk
  obtain ⟨P,Q,hlinks,-,-,hd⟩ := d.pair
  exact (show ColdSides H F A B P Q b M L from ⟨d,he,hl,ht,hc,hAB,hlinks,hd⟩).impossible

theorem ColdCore.anchor_leaf [Infinite α] (h : ColdCore H b M L)
    (hl : Low α M L) (he : Earlier α M) (ht : SmallTools α M L) :
    ∀ x ∈ anchors H b, deg H x = 1 := by
  intro x hx
  have hlow := h.low hx
  have hpos := one_le_deg (anchors_vertices hx)
  by_contra hn
  exact (h.drop he hx (by omega)).impossible hl he ht

end PA757
