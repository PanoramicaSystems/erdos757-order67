module

public import CutParts

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Passing a partition through the marked potential.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F A B C D : System α} {x p : α} {b : α → ℕ}

theorem Sufficient.away (hb : Sufficient (A ∪ B) b) (hna : A.Nonempty)
    (hi : (verts A ∩ verts B).card ≤ 1) :
    ∃ x ∈ verts A, 0 < b x ∧ x ∉ verts B := by
  by_contra hn
  have hs := hb.2 A Finset.subset_union_left hna
  have sub : ((verts A).filter fun x => 0 < b x ∨ x ∈ verts ((A ∪ B) \ A)) ⊆
      verts A ∩ verts B := by
    intro x hx
    obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_inter.mpr ⟨hx, ?_⟩
    rcases hx' with hm | hm
    · by_contra h
      exact hn ⟨x, hx, hm, h⟩
    obtain ⟨e, he, hxe⟩ := in_verts_iff.mp hm
    obtain ⟨he, hne⟩ := Finset.mem_sdiff.mp he
    exact mem_verts_of_mem ((Finset.mem_union.mp he).resolve_left hne) hxe
  exact (by omega : ¬ 2 ≤ 1) ((hs.trans (Finset.card_le_card sub)).trans hi)

theorem Sufficient.disjoint_left (hb : Sufficient (A ∪ B) b)
    (hv : Disjoint (verts A) (verts B)) : Sufficient A (restrictMarks A b) := by
  apply hb.closed
  refine ⟨Finset.subset_union_left, ?_⟩
  intro e he hn
  rcases Finset.mem_union.mp he with he|he
  · exact he
  exact (hn (hv.symm.mono_left (edge_subset_verts he))).elim

def branchMarks (A : System α) (b : α → ℕ) (p : α) : α → ℕ :=
  restrictMarks A (fun x => if x = p then 1 else b x)

theorem Sufficient.branch (hb : Sufficient (A ∪ B) b)
    (hi : verts A ∩ verts B = {p}) : Sufficient A (branchMarks A b p) := by
  refine ⟨fun _ hx => restrictMarks_zero _ _ hx, ?_⟩
  intro F hf hn
  apply le_trans (hb.2 F (Finset.Subset.trans hf Finset.subset_union_left) hn)
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx, hmark⟩ := Finset.mem_filter.mp hx
  have hv := verts_mono hf hx
  refine Finset.mem_filter.mpr ⟨hx, ?_⟩
  unfold branchMarks
  rw [restrictMarks_apply hv]
  split
  · exact Or.inl (by decide)
  rename_i hne
  rcases hmark with h|h
  · exact Or.inl h
  obtain ⟨e, he, hxe⟩ := in_verts_iff.mp h
  obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
  rcases Finset.mem_union.mp he with ha|hb
  · exact Or.inr (mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨ha,hn⟩) hxe)
  have ht := Finset.mem_inter.mpr ⟨hv, mem_verts_of_mem hb hxe⟩
  rw [hi, Finset.mem_singleton] at ht
  exact (hne ht).elim

theorem weight_branch (hp : p ∈ verts A) (b : α → ℕ) :
    weight A (branchMarks A b p) + b p = weight A b + 1 := by
  unfold branchMarks
  rw [weight_restrict]
  unfold weight
  let f (x : α) := if x = p then 1 else b x
  have he : ∑ x ∈ (verts A).erase p, f x = ∑ x ∈ (verts A).erase p, b x :=
    Finset.sum_congr rfl (fun x hx => by simp [f, (Finset.mem_erase.mp hx).1])
  have hn : f p = 1 := by simp [f]
  have h1 := Finset.add_sum_erase (verts A) f hp
  have h2 := Finset.add_sum_erase (verts A) b hp
  change (∑ x ∈ verts A, f x) + _ = _
  omega

theorem weight_cut (hi : verts A ∩ verts B = {p}) (b : α → ℕ) :
    weight A (branchMarks A b p) + weight B (branchMarks B b p) + b p =
      weight (A ∪ B) b + 2 := by
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp (show p ∈ verts A ∩ verts B by simp [hi])
  have h : (∑ x ∈ verts A ∪ verts B, b x) + ∑ x ∈ verts A ∩ verts B, b x =
      (∑ x ∈ verts A, b x) + ∑ x ∈ verts B, b x := Finset.sum_union_inter
  rw [hi, Finset.sum_singleton, ← verts_union] at h
  change weight (A ∪ B) b + b p = weight A b + weight B b at h
  have h1 := weight_branch ha b
  have h2 := weight_branch hb b
  omega

theorem excess_disjoint (ha : InA (A ∪ B)) (hd : Disjoint A B)
    (hv : Disjoint (verts A) (verts B)) (b : α → ℕ) :
    Excess (A ∪ B) b = Excess A (restrictMarks A b) + Excess B (restrictMarks B b) := by
  rw [excess_restrict, excess_restrict, Excess_eq, Excess_eq, Excess_eq, weight_union hv]
  unfold U
  rw [tau_union_of_disjoint (ha.mono Finset.subset_union_left).edges_nonempty
    (ha.mono Finset.subset_union_right).edges_nonempty hv, ncomp_union_of_disjoint hv,
    Finset.card_union_of_disjoint hd, verts_union, Finset.card_union_of_disjoint hv]
  omega

theorem excess_active (ha : InA (A ∪ B)) (hc : Connected (A ∪ B))
    (hna : A.Nonempty) (hnb : B.Nonempty) (hd : Disjoint A B)
    (hi : verts A ∩ verts B = {p}) (hpa : Available A p) (hpb : Available B p)
    (b : α → ℕ) :
    Excess A (branchMarks A b p) + Excess B (branchMarks B b p) + 21 + (b p : ℤ)
      ≤ Excess (A ∪ B) b := by
  have hn := hc.ncomp_eq_one ha
  have hnA := (hc.left_of_cut hna hd hi).ncomp_eq_one (ha.mono Finset.subset_union_left)
  have hc' : Connected (B ∪ A) := by rw [Finset.union_comm]; exact hc
  have hnB := (hc'.left_of_cut hnb hd.symm ((Finset.inter_comm _ _).trans hi)).ncomp_eq_one
    (ha.mono Finset.subset_union_right)
  have hw := weight_cut hi b
  have ht := tau_union_saving hpa hpb
  have hv := Finset.card_union_add_card_inter (verts A) (verts B)
  rw [hi, Finset.card_singleton, ← verts_union] at hv
  have hm := Finset.card_union_of_disjoint hd
  rw [Excess_eq, Excess_eq, Excess_eq]
  unfold U
  omega

theorem excess_remark_le_iff (ha : InA H) (hf : F ⊆ H) (hv : verts F = verts H)
    (ht : tau F = tau H) (b : α → ℕ) :
    Excess F (remark H F b) ≤ Excess H b ↔ ncomp F ≤ ncomp H + 2 * (H \ F).card := by
  have hw := weight_remark_balance ha hf b
  rw [hv, Finset.sdiff_self, Finset.sum_empty] at hw
  rw [Excess_eq, Excess_eq]
  have hm := Finset.card_sdiff_add_card_eq_card hf
  unfold U
  rw [ht, hv]
  omega

end PA757
