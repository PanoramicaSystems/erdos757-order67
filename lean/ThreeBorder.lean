import BorderTwoEnd
/- A three-contact side is cut-free. External contacts remain marked under splitting.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem Challenge.width (h : Challenge H M) (sub : A ⊂ H) (ne : A.Nonempty) :
    3 ≤ (border H A).card := by
  have n : (H \ A).Nonempty := Finset.sdiff_nonempty.mpr sub.2
  exact h.linked.2 A (H \ A) ne n Finset.disjoint_sdiff
    (by rw [Finset.union_comm,Finset.sdiff_union_of_subset sub.1])

theorem outside_contacts (h : Challenge H M) (sub : T ⊂ H)
    (na : A.Nonempty) (eq : A ∪ B = T) (_dis : Disjoint A B) :
    3 ≤ (verts A ∩ verts B).card + ((border H T ∩ verts A) \ verts B).card := by
  have at' : A ⊆ T := eq ▸ Finset.subset_union_left
  have h3 := h.width (Finset.ssubset_of_subset_of_ssubset at' sub) na
  refine h3.trans ((Finset.card_le_card ?_).trans (Finset.card_union_le _ _))
  intro x hx
  obtain ⟨xa,xh⟩ := Finset.mem_inter.mp hx
  by_cases xb : x ∈ verts B
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨xa,xb⟩)
  apply Finset.mem_union_right
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨verts_mono at' xa,?_⟩,xa⟩,xb⟩
  obtain ⟨e,he,xe⟩ := in_verts_iff.mp xh
  obtain ⟨eh,ea⟩ := Finset.mem_sdiff.mp he
  have en : e ∉ T := by
    rw [← eq]
    intro h
    exact xb (mem_verts_of_mem ((Finset.mem_union.mp h).resolve_left ea) xe)
  exact mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨eh,en⟩) xe

theorem Challenge.free_three (h : Challenge H M) (sub : T ⊂ H) (nt : T.Nonempty)
    (three : (border H T).card ≤ 3) : CutFree T := by
  refine ⟨nt,?_⟩
  intro A B na nb dis eq
  have la := outside_contacts h sub na eq dis
  have lb := outside_contacts h sub nb ((Finset.union_comm _ _).trans eq) dis.symm
  rw [Finset.inter_comm (verts B) (verts A)] at lb
  let X := (border H T ∩ verts A) \ verts B
  let Y := (border H T ∩ verts B) \ verts A
  have dx : Disjoint X Y := Finset.disjoint_left.mpr (fun x hx hy =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hy).1).2)
  have sb : X ∪ Y ⊆ border H T := Finset.union_subset
    (Finset.sdiff_subset.trans Finset.inter_subset_left)
    (Finset.sdiff_subset.trans Finset.inter_subset_left)
  have hc := (Finset.card_le_card sb).trans three
  rw [Finset.card_union_of_disjoint dx] at hc
  unfold X Y at hc
  omega

def MarkedIn (H T : sys) (b : ℝ → ℕ) : Prop := ∀ x ∈ border H T, 0 < b x

theorem Border.marked (h : Border H A B I M) : MarkedIn H A (pins I) := by
  intro x hx
  exact pins_pos.mpr (h.boundary ▸ hx)

namespace MarkedIn
variable (r : MarkedIn H T b)
include r

theorem down (sub : F ⊆ T) : MarkedIn H F (remark T F b) := by
  intro x hx
  obtain ⟨xf,xh⟩ := Finset.mem_inter.mp hx
  rw [remark_apply xf]
  obtain ⟨e,he,xe⟩ := in_verts_iff.mp xh
  obtain ⟨eh,ef⟩ := Finset.mem_sdiff.mp he
  by_cases et : e ∈ T
  · have := one_le_deg (mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨et,ef⟩) xe)
    omega
  have := r x (Finset.mem_inter.mpr ⟨verts_mono sub xf,
    mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨eh,et⟩) xe⟩)
  omega

theorem piece (hc : C ∈ comps T) : MarkedIn H C b := by
  intro x hx
  obtain ⟨xc,xh⟩ := Finset.mem_inter.mp hx
  obtain ⟨e,he,xe⟩ := in_verts_iff.mp xh
  obtain ⟨eh,ec⟩ := Finset.mem_sdiff.mp he
  have cl := isClosedIn_of_mem_comps hc
  have et : e ∉ T := fun h => ec (cl.2 _ h (Finset.not_disjoint_iff.mpr ⟨x,xe,xc⟩))
  exact r x (Finset.mem_inter.mpr ⟨verts_mono cl.1 xc,
    mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨eh,et⟩) xe⟩)

theorem bound : (border H T).card ≤ weight T b :=
  (Finset.card_le_card (show border H T ⊆ anchors T b from fun x hx =>
    mem_anchors.mpr ⟨(Finset.mem_inter.mp hx).1,r x hx⟩)).trans (anchors_card_le _ _)

theorem three (h : Challenge H M) (sub : T ⊂ H) (ne : T.Nonempty) : 3 ≤ weight T b :=
  (h.width sub ne).trans r.bound

theorem price (h : Challenge H M) (sub : T ⊂ H) (s : Sufficient T b) (w : 4 ≤ weight T b) :
    90 ≤ cost T b := by
  by_contra! no
  have a := h.a.mono sub.1
  have lt := (Finset.card_lt_card sub).trans_le h.m
  obtain ⟨F,sp⟩ := h.prior.splits a s lt (by omega)
  have pcs := split_pieces h.prior h.light a sp lt.le (fun _ => lt) (by omega) (by omega)
  have lim := pcs.sum_val
  have pos := Finset.sum_nonneg (s:=comps F) pcs.pos
  have cap := cost_split a.inA sp
  have ww := sp.weight_eq a.inA
  have tri : ∀ C ∈ comps F, 3 ≤ weight C (remark T F b) := by
    intro C hc
    have le := (isClosedIn_of_mem_comps hc).1.trans sp.sub
    exact ((r.down sp.sub).piece hc).three h
      (Finset.ssubset_of_subset_of_ssubset le sub) (nonempty_of_mem_comps hc)
  have hh := Finset.sum_le_sum (s:=comps F) tri
  rw [Finset.sum_const,smul_eq_mul,sum_weight_comps pcs.a.inA] at hh
  omega

end MarkedIn
#print axioms Challenge.free_three
#print axioms MarkedIn.price
end PA757.Review.Psi
