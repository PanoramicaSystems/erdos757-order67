import Leaf

/-!
Deleting a point excluded from all minimum transversals preserves the
minimum size. We keep the other vertices on the ground until the bound
shows that none of them became isolated.
-/

namespace Descent
open Liu757 OpenProblemsLab.HY

/-- A smaller residual cover would give a minimum using the deleted point. -/
theorem unavailable_drop_eq {E : Family ℕ} {x : ℕ} (hc : Clean E)
    (bx : ¬ Available E x) : τ (del E {x}) = τ E := by
  have sub := del_subset E {x}
  refine (hc.tau_mono sub).antisymm ?_
  by_contra h
  obtain ⟨T,hT⟩ := (hc.mono sub).opt
  have upper := Finset.card_union_le T {x}
  rw [Finset.card_singleton,hT.2] at upper
  have lower := tau_le hT.1.of_del
  exact bx ⟨T ∪ {x},⟨hT.1.of_del,by omega⟩,Finset.mem_union_right _ (Finset.mem_singleton_self x)⟩

/-- An unavailable supported point costs three units of vertex weight
and at least one further unit for an incident edge. -/
theorem one_bad (bound : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
    {E : Family ℕ} {x : ℕ} (q : InQ E) (hx : x ∈ verts E) (bx : ¬ Available E x) :
    9 * τ E + 4 ≤ 3 * (verts E).card + E.card := by
  have sub := Finset.singleton_subset_iff.mpr hx
  have hv := verts_del_card sub
  rw [Finset.card_singleton] at hv
  have hm := del_lt sub (Finset.singleton_nonempty x)
  have hb := bound (q.mono (del_subset E {x}))
  rw [unavailable_drop_eq q.clean bx] at hb
  omega

/-- At slack at most six, paying one additional point can cover both
an unavailable point and any other point of the original support. -/
theorem two_pay (bound : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
    {E : Family ℕ} {x y : ℕ} (q : InQ E) (hx : x ∈ verts E) (hy : y ∈ verts E)
    (ne : x ≠ y) (bx : ¬ Available E x) (ht : 3 * (verts E).card + E.card ≤ 9 * τ E + 6) :
    ∃ T : Finset ℕ, IsTransversal E T ∧ T.card ≤ τ E + 1 ∧ x ∈ T ∧ y ∈ T := by
  have sub := Finset.singleton_subset_iff.mpr hx
  have hd := q.mono (del_subset E {x})
  have cost := unavailable_drop_eq q.clean bx
  have hm := del_lt sub (Finset.singleton_nonempty x)
  have hg : verts (del E {x}) ⊆ verts E \ {x} :=
    LeafProof.ground_del (Finset.Subset.refl _) _
  have hsize := Finset.card_sdiff_add_card_eq_card sub
  rw [Finset.card_singleton] at hsize
  have hb := bound hd
  -- A second lost vertex would consume at least seven units altogether.
  have full : verts (del E {x}) = verts E \ {x} :=
    Finset.eq_of_subset_of_card_le hg (by omega)
  have ry : y ∈ verts (del E {x}) := by
    rw [full]
    exact Finset.mem_sdiff.mpr ⟨hy,fun h => ne (Finset.mem_singleton.mp h).symm⟩
  have ay : Available (del E {x}) y := by
    by_contra hny
    have hbad := one_bad bound hd ry hny
    have hv := Finset.card_le_card hg
    omega
  obtain ⟨T,hT,hyt⟩ := ay
  refine ⟨T ∪ {x},hT.1.of_del,?_,Finset.mem_union_right _ (Finset.mem_singleton_self x),
    Finset.mem_union_left _ hyt⟩
  exact (Finset.card_union_le T {x}).trans_eq (by rw [Finset.card_singleton,hT.2,cost])

end Descent
