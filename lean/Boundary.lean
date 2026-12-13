import Descend
/- Subcubic §2. Two sides of an edge partition and the exact contact bill.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

noncomputable def border (H A : sys) := verts A ∩ verts (H \ A)

structure Border (H A B : sys) (I : link) (M : ℕ) : Prop where
  base : Challenge H M
  na : A.Nonempty
  nb : B.Nonempty
  dis : Disjoint A B
  eq : A ∪ B = H
  hit : verts A ∩ verts B = I

namespace Border
variable (h : Border H A B I M)
include h

theorem rev : Border H B A I M :=
  ⟨h.base,h.nb,h.na,h.dis.symm,(Finset.union_comm _ _).trans h.eq,
    (Finset.inter_comm _ _).trans h.hit⟩
theorem other : H \ A = B := by
  rw [← h.eq]
  ext e
  simp only [Finset.mem_sdiff,Finset.mem_union]
  exact ⟨fun k => k.1.resolve_left k.2, fun k => ⟨.inr k,Finset.disjoint_right.mp h.dis k⟩⟩

theorem boundary : border H A = I := by rw [border,h.other,h.hit]
theorem sub : A ⊆ H := h.eq ▸ Finset.subset_union_left
theorem m : A.card + B.card = H.card := (Finset.card_union_of_disjoint h.dis).symm.trans (congrArg Finset.card h.eq)
theorem n : (verts A).card + (verts B).card = (verts H).card + I.card := by
  have := Finset.card_union_add_card_inter (verts A) (verts B)
  rwa [← verts_union,h.eq,h.hit,eq_comm] at this
theorem degrees (x : ℝ) : deg H x = deg A x + deg B x := by rw [← h.eq,deg_union h.dis]
theorem fewer : A.card < H.card := by have := h.m;have := h.nb.card_pos;omega
theorem strict : A ⊂ H := ⟨h.sub,fun hh => (not_le.mpr h.fewer) (Finset.card_le_card hh)⟩
theorem a : Allowed A := h.base.a.mono h.sub
theorem lt : A.card < M := h.fewer.trans_le h.base.m
theorem vertices : I ⊆ verts A := by rw [← h.hit];exact Finset.inter_subset_left
theorem two : 2 ≤ I.card := by rw [← h.hit];exact h.base.c.2 A B h.na h.nb h.dis h.eq

theorem low (hx : x ∈ I) : deg A x ≤ 2 := by
  have := one_le_deg (h.rev.vertices hx)
  have := h.base.a.subcubic x
  have := h.degrees x
  omega

theorem internal (hx : x ∈ verts A) (nx : x ∉ I) : deg A x = deg H x := by
  have no : x ∉ verts B := fun hb => nx (h.hit ▸ Finset.mem_inter.mpr ⟨hx,hb⟩)
  have := h.degrees x
  have : ¬ 0 < deg B x := fun d => no (mem_verts_of_deg_pos d)
  omega

theorem leaf_contact (dx : deg A x = 1) : x ∈ I := by
  have hx : x ∈ verts A := mem_verts_of_deg_pos (by omega)
  by_contra no
  have := h.internal hx no
  have := h.base.min_deg (verts_mono h.sub hx)
  omega

theorem s : Sufficient A (pins I) := by
  rw [← Finset.inter_eq_right.mpr h.vertices]
  apply remark_pins (h.base.c.remark h.strict)
  intro x hx bx
  rw [remark_apply hx,Pi.zero_apply,zero_add,h.other] at bx
  rw [← h.hit]
  exact Finset.mem_inter.mpr ⟨hx,mem_verts_of_deg_pos bx⟩

theorem lm : LowMarks A (pins I) := fun _ _ hx => h.low (pins_pos.mp hx)
theorem w : weight A (pins I) = I.card := by rw [pins_card,Finset.inter_eq_right.mpr h.vertices]
theorem nonneg : 0 ≤ cost A (pins I) := h.base.prior.nonneg h.a h.s h.lt
theorem t : tau H ≤ tau A + tau B := by rw [← h.eq];exact tau_union_le h.a.inA h.rev.a.inA

theorem bill : cost A (pins I) + cost B (pins I) ≤ val H + 252*(I.card:ℤ) - 90
    - 657*((tau A:ℤ) + tau B - tau H) := by
  have hj := J_union A B
  rw [h.eq] at hj
  have := h.n
  have := h.m
  rw [val_eq]
  unfold cost
  rw [h.w,h.rev.w]
  omega

theorem hold (zero : tau H = tau A + tau B) (yes : CanPrescribe A X) :
    tau (del B X) = tau B := by
  obtain ⟨U,hu,xu⟩ := yes
  obtain ⟨V,hv,_⟩ := exists_tauSet (h.rev.a.inA.mono (del_subset B X)).edges_nonempty
  have tr : IsTransversal H (U ∪ V) := by
    rw [← h.eq]
    intro e he
    rcases Finset.mem_union.mp he with he|he
    · exact isTransversal_mono Finset.subset_union_left hu.1 e he
    exact isTransversal_mono (Finset.union_subset_union xu (Finset.Subset.refl _))
      (transversal_del_extend hv.1) _ he
  have := (tau_le_card tr).trans (Finset.card_union_le _ _)
  rw [hu.2,hv.2] at this
  exact le_antisymm (tau_del_bounds h.rev.a.inA X).1 (by omega)

theorem after (zero : tau H = tau A + tau B) (yes : CanPrescribe A (insert x X)) :
    ¬ Available (del B X) x := by
  rintro ⟨V,hv,hx⟩
  obtain ⟨U,hu,sub⟩ := yes
  have xu := (Finset.insert_subset_iff.mp sub).2
  have tr : IsTransversal H (U ∪ V) := by
    rw [← h.eq]
    intro e he
    rcases Finset.mem_union.mp he with he|he
    · exact isTransversal_mono Finset.subset_union_left hu.1 e he
    exact isTransversal_mono (Finset.union_subset_union xu (Finset.Subset.refl _))
      (transversal_del_extend hv.1) _ he
  have := tau_le_card tr
  have := Finset.card_union_add_card_inter U V
  have := Finset.card_pos.mpr (show (U ∩ V).Nonempty from
    ⟨x,Finset.mem_inter.mpr ⟨(Finset.insert_subset_iff.mp sub).1,hx⟩⟩)
  have := (tau_del_bounds h.rev.a.inA X).1
  have := hu.2
  have := hv.2
  omega

theorem cold (zero : tau H = tau A + tau B) (av : Available A x) : ¬ Available B x := by
  intro other
  have hv := tau_union_saving av other
  rw [h.eq] at hv
  omega

end Border
#print axioms Border.bill
#print axioms Border.after
end PA757.Review.Psi
