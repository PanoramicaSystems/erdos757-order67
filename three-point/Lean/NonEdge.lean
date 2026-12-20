import OneBad

namespace Descent
open Liu757 OpenProblemsLab.HY

/-- Deleting two incompatible nonadjacent points of degree at least two
from a family of slack one leaves a tight family on the full remaining
ground. The two disjoint stars account for all four lost edges. -/
theorem nonedge_delete
    (bd : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
    {E : Family ℕ} {x y : ℕ} (q : InQ E)
    (s : 3 * (verts E).card + E.card = 9 * τ E + 1)
    (hx : x ∈ verts E) (hy : y ∈ verts E) (ne : x ≠ y)
    (nc : ∀ e ∈ E, x ∈ e → y ∉ e) (inc : ¬ Compatible E x y)
    (dx : deg E x ≠ 1) (dy : deg E y ≠ 1) :
    let F := del E {x,y}
    τ F + 1 = τ E ∧ 3 * (verts F).card + F.card = 9 * τ F ∧
      verts F = verts E \ {x,y} ∧ (E \ F).card ≤ 4 := by
  intro F
  have sub : F ⊆ E := del_subset _ _
  have qF := q.mono sub
  -- A saving of two would give a minimum containing both points.
  have save : τ E ≤ τ F + 1 := by
    by_contra h
    obtain ⟨T,hT⟩ := qF.clean.opt
    have hit : IsTransversal E (T ∪ {x,y}) := IsTransversal.of_del hT.1
    have upper := Finset.card_union_le T ({x,y} : Finset ℕ)
    rw [Finset.card_pair ne,hT.2] at upper
    have lower := tau_le hit
    exact inc ⟨_,⟨hit,by omega⟩,Finset.mem_union_right _ (by simp),
      Finset.mem_union_right _ (by simp)⟩
  -- Each star contains at least two edges and they have no common edge.
  have pos (u : ℕ) (hu : u ∈ verts E) : 0 < deg E u := by
    obtain ⟨e,he,hue⟩ := mem_verts.mp hu
    exact Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hue⟩⟩
  have stars (u : ℕ) (hu : u ∈ ({x,y} : Finset ℕ)) :
      E.filter (u ∈ ·) ⊆ E \ F := by
    intro e he
    obtain ⟨hem,hue⟩ := Finset.mem_filter.mp he
    exact Finset.mem_sdiff.mpr ⟨hem,fun hf =>
      Finset.disjoint_left.mp (mem_del.mp hf).2 hue hu⟩
  have dis : Disjoint (E.filter (x ∈ ·)) (E.filter (y ∈ ·)) := by
    refine Finset.disjoint_left.mpr ?_
    intro e hex hey
    obtain ⟨he,hxe⟩ := Finset.mem_filter.mp hex
    exact nc e he hxe (Finset.mem_filter.mp hey).2
  have lost : deg E x + deg E y ≤ (E \ F).card := by
    unfold deg
    rw [← Finset.card_union_of_disjoint dis]
    exact Finset.card_le_card (Finset.union_subset (stars x (by simp)) (stars y (by simp)))
  have px := pos x hx
  have py := pos y hy
  have rm := Finset.card_sdiff_add_card_eq_card sub
  have pair : ({x,y} : Finset ℕ) ⊆ verts E := by simp [Finset.insert_subset_iff,hx,hy]
  have rv := Finset.card_sdiff_add_card_eq_card pair
  rw [Finset.card_pair ne] at rv
  have ground : verts F ⊆ verts E \ {x,y} :=
    LeafProof.ground_del (Finset.Subset.refl _) _
  have hv := Finset.card_le_card ground
  have hb := bd qF
  -- At least ten units of weight were lost. The bound on F and the
  -- saving limit force equality throughout, ruling out new isolates.
  exact ⟨by omega,by omega,Finset.eq_of_subset_of_card_le ground (by omega),by omega⟩

end Descent
