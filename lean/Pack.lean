import Conclude
/- Local §1. Point selections and their behaviour under restriction.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F A B C : sys} {T V X : link} {x y z : ℝ}

def Share (H : sys) (x z : ℝ) := ∃ e ∈ H, x ∈ e ∧ z ∈ e

/-- Eligibility is vacuous on a leaf. For two incidences it is exactly
the opposite-neighbour condition of Local §1. -/
structure Eligible (H : sys) (x : ℝ) : Prop where
  mem : x ∈ verts H
  low : deg H x ≤ 2
  opp : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → x ∈ e → x ∈ f →
    ∀ a ∈ e, a ≠ x → ∀ b ∈ f, b ≠ x → ∀ z, Share H a z → Share H b z → z = x

structure Pack (H : sys) (T : link) : Prop where
  yes : ∀ x ∈ T, Eligible H x
  apart : ∀ x ∈ T, ∀ y ∈ T, ∀ z, Share H x z → Share H y z → x = y

theorem Share.symm (h : Share H x z) : Share H z x := by
  obtain ⟨e,he,hx,hz⟩ := h
  exact ⟨e,he,hz,hx⟩
theorem Share.mono (h : Share F x z) (hf : F ⊆ H) : Share H x z := by
  obtain ⟨e,he,hx,hz⟩ := h
  exact ⟨e,hf he,hx,hz⟩
theorem Share.mem (h : Share H x z) : x ∈ verts H := by
  obtain ⟨e,he,hx,_⟩ := h
  exact mem_verts_of_mem he hx
theorem Share.self (h : x ∈ verts H) : Share H x x := by
  obtain ⟨e,he,hx⟩ := in_verts_iff.mp h
  exact ⟨e,he,hx,hx⟩
theorem Share.adj (h : Share H x z) (ne : x ≠ z) : (adjGraph H).Adj x z :=
  adj_iff_incident.mpr ⟨ne,h⟩

theorem Eligible.leaf (dx : deg H x = 1) : Eligible H x := by
  refine ⟨mem_verts_of_deg_pos (by omega),by omega,?_⟩
  intro e he f hf ne hx hy
  exact (ne (leaf_only dx hf hy he hx)).elim

theorem Eligible.restrict (h : Eligible H x) (sub : F ⊆ H) (hx : x ∈ verts F) :
    Eligible F x :=
  ⟨hx,(deg_mono sub x).trans h.low,fun e he f hf ne hxe hxf a ha an b hb bn z u v =>
    h.opp e (sub he) f (sub hf) ne hxe hxf a ha an b hb bn z (u.mono sub) (v.mono sub)⟩

theorem Pack.sub (h : Pack H T) : T ⊆ verts H := fun _ hx => (h.yes _ hx).mem

theorem Pack.mono (h : Pack H T) (ht : V ⊆ T) : Pack H V :=
  ⟨fun _ hx => h.yes _ (ht hx),fun _ hx _ hy => h.apart _ (ht hx) _ (ht hy)⟩

theorem Pack.restrict (h : Pack H T) (hf : F ⊆ H) : Pack F (T ∩ verts F) :=
  ⟨fun _ hx => (h.yes _ (Finset.mem_inter.mp hx).1).restrict hf (Finset.mem_inter.mp hx).2,
    fun _ hx _ hy z u v => h.apart _ (Finset.mem_inter.mp hx).1 _ (Finset.mem_inter.mp hy).1 z
      (u.mono hf) (v.mono hf)⟩

theorem Pack.single (h : Eligible H x) : Pack H {x} := by
  exact ⟨fun y hy => (Finset.mem_singleton.mp hy).symm ▸ h, fun _ hx _ hy _ _ _ =>
    (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm⟩

theorem best_exists (H : sys) : ∃ T, Pack H T ∧ ∀ V, Pack H V → V.card ≤ T.card := by
  classical
  let S := (verts H).powerset.filter (Pack H)
  have h : S.Nonempty := ⟨∅,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),⟨by simp,by simp⟩⟩⟩
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image S Finset.card h
  exact ⟨T,(Finset.mem_filter.mp hT).2,fun V hV =>
    hmax V (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hV.sub,hV⟩)⟩

noncomputable def J (H : sys) : ℕ := (best_exists H).choose.card
theorem best (H : sys) : ∃ T, Pack H T ∧ T.card = J H :=
  ⟨_,(best_exists H).choose_spec.1,rfl⟩

theorem Pack.le (h : Pack H T) : T.card ≤ J H := (best_exists H).choose_spec.2 T h
theorem Eligible.one (h : Eligible H x) : 1 ≤ J H := by simpa using (Pack.single h).le
theorem J_zero (n : ∀ x, ¬ Eligible H x) : J H = 0 := by
  obtain ⟨T,hT,eq⟩ := best H
  rw [← eq]
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x hx => n x (hT.yes x hx))
@[simp] theorem J_empty : J ∅ = 0 := J_zero (fun x h => by simpa [verts] using h.mem)

theorem J_le : J H ≤ (verts H).card := by
  obtain ⟨T,hT,eq⟩ := best H
  exact eq ▸ Finset.card_le_card hT.sub

theorem J_union (A B : sys) : J (A ∪ B) ≤ J A + J B := by
  obtain ⟨T,hT,h⟩ := best (A ∪ B)
  have he : T = T ∩ verts A ∪ T ∩ verts B := by
    rw [← Finset.inter_union_distrib_left,← verts_union,Finset.inter_eq_left.mpr hT.sub]
  rw [← h,he]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    (hT.restrict Finset.subset_union_left).le (hT.restrict Finset.subset_union_right).le)

theorem J_components (a : InA H) : J H ≤ ∑ C ∈ comps H, J C := by
  obtain ⟨T,hT,eq⟩ := best H
  have sub : T ⊆ (comps H).biUnion (fun C => T ∩ verts C) := by
    intro x hx
    have hv := hT.sub hx
    rw [← biUnion_verts_comps a] at hv
    obtain ⟨C,hc,hxc⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨C,hc,Finset.mem_inter.mpr ⟨hx,hxc⟩⟩
  rw [← eq]
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ hc => (hT.restrict (isClosedIn_of_mem_comps hc).1).le))

theorem pack_loss (hT : Pack H T) (hf : F ⊆ H) :
    T.card ≤ J F + (T \ verts F).card := by
  have := (hT.restrict hf).le
  have := Finset.card_sdiff_add_card_inter T (verts F)
  omega

theorem J_loss (hf : F ⊆ H) : J H ≤ J F + (verts H \ verts F).card := by
  obtain ⟨T,hT,eq⟩ := best H
  have := pack_loss hT hf
  have sub : T \ verts F ⊆ verts H \ verts F := fun _ h =>
    Finset.mem_sdiff.mpr ⟨hT.sub (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩
  have := Finset.card_le_card sub
  omega

theorem J_deficit (a : Allowed H) : J H + 3*H.card ≤ 3*(verts H).card := by
  obtain ⟨T,hT,eq⟩ := best H
  have ht : (verts H).filter (· ∈ T) = T := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨hT.sub h,h⟩⟩
  have h : (∑ x ∈ verts H, ((if x ∈ T then 1 else 0) + deg H x)) ≤
      ∑ _ ∈ verts H, (3:ℕ) := by
    apply Finset.sum_le_sum
    intro x _
    split
    next hx => have := (hT.yes _ hx).low; omega
    next => have := a.subcubic x; omega
  rw [Finset.sum_add_distrib,← Finset.sum_filter,ht,Finset.sum_const,Finset.sum_const,
    sum_deg_eq a.inA.1,smul_eq_mul,smul_eq_mul] at h
  omega

end PA757.Review.Psi
