import Leaf

/-!
For a tight residual family whose support omits at most the two designated
vertices of the host, each connected component can contain the residual
ends of at most two extra edges. This is the single-component capacity
estimate for the four-edge assignment.
-/

namespace Descent

open Liu757 OpenProblemsLab.HY

private theorem capacity_gap
    (bd : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
    (p4 : PropFour ℕ) {A : Family ℕ} (q : InQ A) (ne : A.Nonempty)
    (joined : Joined A) (tight : 3 * (verts A).card + A.card ≤ 9 * τ A) :
    (verts A).card ≤ A.card + 2 := by
  have piece : Piece A := ⟨ne,q.clean,LeafProof.critical bd q tight,joined⟩
  rcases (p4 A A q.admiss piece).bound with h|h
  · have bare := tight_bare bd p4 q tight
    unfold excess pot potOn at h
    rw [bare.zero,q.bill] at h
    omega
  · have hpot := h.1
    unfold pot potOn at hpot
    rw [q.bill] at hpot
    omega

/-- In a residual tight component, no more than two extra edges of the
host avoid every other component. The two omitted vertices may coincide. -/
theorem capacity_cut
    (bd : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
    (p4 : PropFour ℕ) {E F : Family ℕ} {x y : ℕ} (q : InQ E) (sub : F ⊆ E)
    (full : verts F = verts E \ {x,y})
    (tight : 3 * (verts F).card + F.card = 9 * τ F) :
    ∀ A ⊆ F, A.Nonempty → Joined A → Disjoint (verts A) (verts (F \ A)) →
    ∀ P ⊆ E \ F, (∀ e ∈ P, Disjoint e (verts (F \ A))) → P.card ≤ 2 := by
  intro A hA ne joined dis P hP avoid
  have qa := q.mono (hA.trans sub)
  have hb : F \ A ⊆ F := Finset.sdiff_subset
  have qb := q.mono (hb.trans sub)
  have split := Finset.union_sdiff_of_subset hA
  have atight : 3 * (verts A).card + A.card ≤ 9 * τ A := by
    have hv := LeafProof.split_verts hA dis
    have hu := tau_add qa.clean qb.clean dis
    rw [split] at hu
    have hc := Finset.card_sdiff_add_card_eq_card hA
    have bb := bd qb
    omega
  have ha := capacity_gap bd p4 qa ne joined atight
  have outside : P ⊆ E := hP.trans Finset.sdiff_subset
  have hu : A ∪ P ⊆ E := Finset.union_subset (hA.trans sub) outside
  have hg := q.gap _ hu (ne.mono Finset.subset_union_left)
  have hd : Disjoint A P := Finset.disjoint_left.mpr
    (fun _ he hp => (Finset.mem_sdiff.mp (hP hp)).2 (hA he))
  rw [Finset.card_union_of_disjoint hd] at hg
  have hv : verts (A ∪ P) ⊆ verts A ∪ {x,y} := by
    intro z hz
    by_cases hxy : z ∈ ({x,y} : Finset ℕ)
    · exact Finset.mem_union.mpr (Or.inr hxy)
    have hf : z ∈ verts F := by
      rw [full]
      exact Finset.mem_sdiff.mpr ⟨verts_mono hu hz,hxy⟩
    have hs := verts_union A (F \ A)
    rw [split] at hs
    rw [hs] at hf
    apply Finset.mem_union.mpr
    left
    refine (Finset.mem_union.mp hf).resolve_right ?_
    intro hzB
    obtain ⟨e,he,hze⟩ := mem_verts.mp hz
    rcases Finset.mem_union.mp he with ha'|hp
    · exact Finset.disjoint_left.mp dis (subset_verts ha' hze) hzB
    · exact Finset.disjoint_left.mp (avoid e hp) hze hzB
  have hc := (Finset.card_le_card hv).trans (Finset.card_union_le _ _)
  have hxy := Finset.card_insert_le x ({y} : Finset ℕ)
  rw [Finset.card_singleton] at hxy
  omega

end Descent
