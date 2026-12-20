import OPL.Liu757.Core

/-!
A vertex cut in the two-section keeps the original ground. In particular, a
triple meeting a removed vertex still joins any two of its surviving vertices.
-/

namespace Descent
open Liu757 OpenProblemsLab.HY

/-- Deleting at most two vertices from the two-section on V leaves two
nonempty sides with no adjacency between them. -/
def FixedCut (E : Family ℕ) (V : Finset ℕ) : Prop :=
  ∃ X Y : Finset ℕ, X ⊆ V ∧ Y ⊆ V ∧ X.Nonempty ∧ Y.Nonempty ∧
    Disjoint X Y ∧ (V \ (X ∪ Y)).card ≤ 2 ∧
    ∀ e ∈ E, Disjoint e X ∨ Disjoint e Y

/-- Every triple meets exactly one surviving side. Assign it to that side. -/
theorem partition_of_cut {E : Family ℕ} (q : InQ E) (cut : FixedCut E (verts E)) :
    ∃ A B : Family ℕ, E = A ∪ B ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      (verts A ∩ verts B).card ≤ 2 := by
  obtain ⟨X, Y, hX, hY, ⟨x, hx⟩, ⟨y, hy⟩, _, hsize, hsep⟩ := cut
  refine ⟨del E Y, del E X, ?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.Subset.antisymm _ (Finset.union_subset (del_subset E Y) (del_subset E X))
    intro e he
    rcases hsep e he with hd | hd
    · exact Finset.mem_union_right _ (mem_del.mpr ⟨he, hd⟩)
    · exact Finset.mem_union_left _ (mem_del.mpr ⟨he, hd⟩)
  · apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨heE, heY⟩ := mem_del.mp he
    have heX := (mem_del.mp hf).2
    have hsub : e ⊆ verts E \ (X ∪ Y) := by
      intro z hz
      refine Finset.mem_sdiff.mpr ⟨subset_verts heE hz, ?_⟩
      intro hzXY
      exact (Finset.mem_union.mp hzXY).elim (Finset.disjoint_left.mp heX hz)
        (Finset.disjoint_left.mp heY hz)
    have hle := (Finset.card_le_card hsub).trans hsize
    rw [q.l3.card3 e heE] at hle
    exact (by decide : ¬ (3 : ℕ) ≤ 2) hle
  · obtain ⟨e, he, hxe⟩ := mem_verts.mp (hX hx)
    exact ⟨e, mem_del.mpr ⟨he, (hsep e he).resolve_left
      (Finset.not_disjoint_iff.mpr ⟨x, hxe, hx⟩)⟩⟩
  · obtain ⟨e, he, hye⟩ := mem_verts.mp (hY hy)
    exact ⟨e, mem_del.mpr ⟨he, (hsep e he).resolve_right
      (Finset.not_disjoint_iff.mpr ⟨y, hye, hy⟩)⟩⟩
  · refine (Finset.card_le_card ?_).trans hsize
    intro z hz
    obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
    refine Finset.mem_sdiff.mpr ⟨verts_mono (del_subset E Y) hzA, ?_⟩
    intro hzXY
    exact (Finset.mem_union.mp hzXY).elim
      (Finset.disjoint_left.mp (verts_del_disjoint E X) hzB)
      (Finset.disjoint_left.mp (verts_del_disjoint E Y) hzA)

private theorem side_survives {A B : Family ℕ} (q : InQ A) (ne : A.Nonempty)
    (small : (verts A ∩ verts B).card ≤ 2) : (verts A \ verts B).Nonempty := by
  obtain ⟨e, he⟩ := ne
  by_contra h
  have hsub : e ⊆ verts A ∩ verts B := by
    intro z hz
    have hzA := subset_verts he hz
    refine Finset.mem_inter.mpr ⟨hzA, ?_⟩
    by_contra hzB
    exact h ⟨z, Finset.mem_sdiff.mpr ⟨hzA, hzB⟩⟩
  have hle := (Finset.card_le_card hsub).trans small
  rw [q.l3.card3 e he] at hle
  exact (by decide : ¬ (3 : ℕ) ≤ 2) hle

/-- Conversely, deleting the shared support disconnects the two-section.
Each side retains a vertex since a triple cannot fit in the shared support. -/
theorem cut_of_partition {E A B : Family ℕ} (q : InQ E)
    (h : E = A ∪ B) (neA : A.Nonempty) (neB : B.Nonempty)
    (small : (verts A ∩ verts B).card ≤ 2) : FixedCut E (verts E) := by
  subst E
  rw [verts_union]
  refine ⟨verts A \ verts B, verts B \ verts A, ?_, ?_,
    side_survives (q.mono Finset.subset_union_left) neA small,
    side_survives (q.mono Finset.subset_union_right) neB (by rw [Finset.inter_comm]; exact small),
    ?_, ?_, ?_⟩
  · exact (Finset.sdiff_subset).trans Finset.subset_union_left
  · exact (Finset.sdiff_subset).trans Finset.subset_union_right
  · exact Finset.disjoint_left.mpr fun _ hz hw =>
      (Finset.mem_sdiff.mp hz).2 (Finset.mem_sdiff.mp hw).1
  · refine (Finset.card_le_card ?_).trans small
    intro z hz
    obtain ⟨hzU, hn⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp hzU with ha | hb
    · refine Finset.mem_inter.mpr ⟨ha, ?_⟩
      by_contra hnb
      exact hn (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, hnb⟩))
    · refine Finset.mem_inter.mpr ⟨?_, hb⟩
      by_contra hna
      exact hn (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb, hna⟩))
  · intro e he
    rcases Finset.mem_union.mp he with ha | hb
    · exact Or.inr (Finset.disjoint_left.mpr fun _ hz hw =>
        (Finset.mem_sdiff.mp hw).2 (subset_verts ha hz))
    · exact Or.inl (Finset.disjoint_left.mpr fun _ hz hw =>
        (Finset.mem_sdiff.mp hw).2 (subset_verts hb hz))

/-- Equivalence on the actual support, without a tightness hypothesis. -/
theorem fixedCut_iff_partition {E : Family ℕ} (q : InQ E) :
    FixedCut E (verts E) ↔
      ∃ A B : Family ℕ, E = A ∪ B ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
        (verts A ∩ verts B).card ≤ 2 := by
  refine ⟨partition_of_cut q, ?_⟩
  rintro ⟨A, B, h, _, neA, neB, small⟩
  exact cut_of_partition q h neA neB small

end Descent
