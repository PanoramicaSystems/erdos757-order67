module

public import ColdOne
public import AnchorHome

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Two components, two links. Minimum transversals on the sides are independent.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F A B G : System α} {b : α → ℕ}
  {x y z : α} {P Q R X Y Z : Finset α} {M L : ℕ}

structure ColdSides (H F A B : System α) (P Q : Finset α) (b : α → ℕ) (M L : ℕ) : Prop where
  drop : ColdDrop H F b M L
  earlier : Earlier α M
  low : Low α M L
  tools : SmallTools α M L
  components : comps F = {A,B}
  distinct : A ≠ B
  links : linkDemands H F = {P,Q}
  disj : Disjoint P Q

namespace ColdSides

variable (s : ColdSides H F A B P Q b M L)
include s

theorem reverse : ColdSides H F B A P Q b M L where
  drop := s.drop
  earlier := s.earlier
  low := s.low
  tools := s.tools
  components := s.components.trans (Finset.pair_comm _ _)
  distinct := s.distinct.symm
  links := s.links
  disj := s.disj

theorem switch : ColdSides H F A B Q P b M L where
  drop := s.drop
  earlier := s.earlier
  low := s.low
  tools := s.tools
  components := s.components
  distinct := s.distinct
  links := s.links.trans (Finset.pair_comm _ _)
  disj := s.disj.symm

theorem left : A ∈ comps F := by rw [s.components]; simp

theorem right : B ∈ comps F := s.reverse.left

theorem left_sub : A ⊆ F := (isClosedIn_of_mem_comps s.left).1

theorem first : P ∈ linkDemands H F := by rw [s.links]; simp

theorem first_card : P.card = 2 := s.drop.pair_size s.first

theorem first_ne : P.Nonempty := Finset.card_pos.mp (by rw [s.first_card]; decide)

theorem k_eq : ncomp F = 2 := by
  rw [ncomp_eq_card_comps,s.components,Finset.card_pair s.distinct]

theorem cover : A ∪ B = F := by
  have h := biUnion_comps s.drop.allowed.inA.edges_nonempty
  rw [s.components,Finset.biUnion_insert,Finset.singleton_biUnion] at h
  exact h

theorem disjoint : Disjoint (verts A) (verts B) :=
  disjoint_verts_of_comps s.left s.right s.distinct

theorem vertices : verts F = verts A ∪ verts B :=
  (congrArg verts s.cover).symm.trans (verts_union _ _)

theorem old_total : weight A b + weight B b = 3 := by
  rw [← weight_union s.disjoint,s.cover,s.drop.old]

theorem old_split : anchors F b = anchors A b ∪ anchors B b := by
  rw [anchors,s.vertices,Finset.filter_union]
  rfl

theorem total : Excess A (remark H F b) + Excess B (remark H F b) ≤ 6 := by
  have hu := s.drop.excess
  rw [s.k_eq,← sum_Excess_comps s.drop.allowed.inA,s.components,Finset.sum_pair s.distinct] at hu
  omega

theorem nonneg : 0 ≤ Excess A (remark H F b) :=
  s.earlier.component_nonneg s.drop.allowed s.drop.enough (by have := s.drop.size; omega) s.left

theorem six : Excess A (remark H F b) ≤ 6 := by
  have := s.total
  have := s.reverse.nonneg
  omega

theorem left_old (hx : x ∈ anchors A b) : x ∈ anchors F b := by
  rw [s.old_split]
  exact Finset.mem_union_left _ hx

theorem old_mark (hx : x ∈ anchors A b) : x ∈ anchors A (remark H F b) := by
  obtain ⟨hx,bx⟩ := mem_anchors.mp hx
  exact mem_anchors.mpr ⟨hx,surviving_mark (verts_mono s.left_sub hx) bx⟩

theorem first_mark (hx : x ∈ P) (hv : x ∈ verts A) : x ∈ anchors A (remark H F b) :=
  mem_anchors.mpr ⟨hv,link_marked b s.first hx⟩

theorem first_side (hx : x ∈ P) : x ∈ verts A ∨ x ∈ verts B := by
  have h := (link_positive s.first hx).2
  rw [s.vertices] at h
  exact Finset.mem_union.mp h

theorem nonadj (hx : x ∈ P) (hy : y ∈ P) : ¬ (adjGraph A).Adj x y := by
  intro hadj
  obtain ⟨hne,e,he,hxe,hye⟩ := adj_iff_incident.mp hadj
  exact linkDemands_nonadj s.drop.core.allowed.inA s.drop.sub.1 s.first hx hy
    (adj_iff_incident.mpr ⟨hne,e,s.left_sub he,hxe,hye⟩)

theorem home (hx : x ∈ verts A) :
    ∃ G, AnchorHome A G (remark H F b) M L ∧ x ∈ verts G := by
  have hsize := Finset.card_le_card s.left_sub
  have hm := s.drop.size
  have hn := s.drop.order
  apply s.tools.home s.low s.earlier (s.drop.allowed.component s.left)
    (connected_component s.drop.allowed.inA s.left) (s.drop.enough.component s.left)
    (by omega) (by omega) s.six _ hx
  intro y hy
  obtain ⟨hy,by'⟩ := mem_anchors.mp hy
  have := s.drop.degrees (verts_mono s.left_sub hy)
  rw [component_deg s.left hy]
  omega

theorem cost (hg : AnchorHome A G (remark H F b) M L)
    (ho : anchors A b ⊆ verts G) (hr : R ⊆ verts G) (hlink : R ⊆ P ∪ Q) :
    U G + (weight A b : ℤ) + (R.card : ℤ) - 2 ≤ Excess A (remark H F b) := by
  have ho' : weight A b ≤ weight G b := by
    rw [← anchors_weight A b]
    exact Finset.sum_le_sum_of_subset ho
  have hr' : R.card ≤ weight G (deg (H \ F)) := by
    rw [Finset.card_eq_sum_ones]
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset hr)
    intro w hw
    rcases Finset.mem_union.mp (hlink hw) with h|h
    · exact (link_positive s.first h).1
    exact (link_positive s.switch.first h).1
  have hw : weight G (remark H F b) = weight G b + weight G (deg (H \ F)) := by
    unfold weight
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ hx => remark_apply (verts_mono
      (Finset.Subset.trans hg.sub s.left_sub) hx)
  have := hg.budget
  omega

theorem conflict (hcov : insert (anchors F b) (linkDemands H F) ⊆ ({X,Y,Z} : System α))
    (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Z) (hzB : z ∈ verts B) :
    Incomp A x y := by
  rintro S hS ⟨hxS,hyS⟩
  have hav := s.earlier.component_available_elsewhere s.drop.allowed s.drop.enough
    (by have := s.drop.size; omega) s.drop.small s.left
    (verts_mono s.reverse.left_sub hzB) (Finset.disjoint_right.mp s.disjoint hzB)
  obtain ⟨T,hT,hzT⟩ := hav
  refine s.drop.bad ⟨S ∪ T,closed_tau_combine s.drop.allowed.inA
    (isClosedIn_of_mem_comps s.left) hS hT,?_⟩
  intro e he
  have he' := hcov he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he'
  rcases he' with rfl|rfl|rfl
  · exact ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_union_left _ hxS⟩⟩
  · exact ⟨y,Finset.mem_inter.mpr ⟨hy,Finset.mem_union_left _ hyS⟩⟩
  exact ⟨z,Finset.mem_inter.mpr ⟨hz,Finset.mem_union_right _ hzT⟩⟩

theorem old_conflict (hx : x ∈ anchors A b) (hy : y ∈ P)
    (hz : z ∈ Q) (hzB : z ∈ verts B) : Incomp A x y :=
  s.conflict (by rw [s.links]) (s.left_old hx) hy hz hzB

theorem pair_conflict (hx : x ∈ P) (hy : y ∈ Q)
    (hz : z ∈ anchors B b) : Incomp A x y := by
  apply s.conflict _ hx hy (s.reverse.left_old hz) (anchors_vertices hz)
  rw [s.links]
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he ⊢
  tauto

theorem lift_old (hg : AnchorHome A G (remark H F b) M L)
    (hx : x ∈ P) (hxG : x ∈ verts G) (hz : z ∈ Q) (hzB : z ∈ verts B) :
    anchors A b ⊆ verts G := by
  intro y hy
  exact (hg.lift hxG (s.first_mark hx (verts_mono hg.sub hxG)) (s.old_mark hy)
    (s.old_conflict hy hx hz hzB).symm).1

theorem one_link (hx : x ∈ P) (hxA : x ∈ verts A)
    (hz : z ∈ Q) (hzB : z ∈ verts B) :
    (weight A b : ℤ) ≤ Excess A (remark H F b) := by
  rcases (anchors A b).eq_empty_or_nonempty with hn|⟨y,hy⟩
  · rw [← anchors_weight,hn,Finset.sum_empty,Nat.cast_zero]
    exact s.nonneg
  obtain ⟨G,hg,hxG⟩ := s.home hxA
  obtain ⟨hyG,hi⟩ := hg.lift hxG (s.first_mark hx hxA) (s.old_mark hy)
    (s.old_conflict hy hx hz hzB).symm
  have hc := s.cost hg (s.lift_old hg hx hxG hz hzB) (Finset.singleton_subset_iff.mpr hxG)
    (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hx))
  have hu := hg.incompatible hxG hyG hi
  rw [Finset.card_singleton] at hc
  omega

end ColdSides
end PA757
