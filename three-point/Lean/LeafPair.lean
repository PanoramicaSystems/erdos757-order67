import ThreeBad

/-!
The leaf case of the nonadjacent-pair argument (PAIR-E). An unavailable
point surviving on actual support prevents a second support loss. This
allows use of the three-point bound without assuming full support after
deletion.
-/

namespace Descent
open Liu757 OpenProblemsLab.HY

theorem leaf_pair
    (bd : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
    (p4 : PropFour ℕ) {E : Family ℕ} {x y : ℕ} (q : InQ E)
    (s : 3 * (verts E).card + E.card = 9 * τ E + 1)
    (hx : x ∈ verts E) (hy : y ∈ verts E) (ne : x ≠ y)
    (nc : ∀ e ∈ E, x ∈ e → y ∉ e) (inc : ¬ Compatible E x y) :
    deg E x ≠ 1 := by
  intro leaf
  have ax : Available E x := by
    by_contra bx
    have := one_bad bd q hx bx
    omega
  let D := del E {x}
  have qd : InQ D := q.mono (del_subset E {x})
  have dt : τ D + 1 = τ E := ax.drop q.clean
  have sub := Finset.singleton_subset_iff.mpr hx
  have dc : D.card < E.card := del_lt sub (Finset.singleton_nonempty x)
  have old : y ∈ verts E \ {x} :=
    Finset.mem_sdiff.mpr ⟨hy,fun h => ne (Finset.mem_singleton.mp h).symm⟩
  -- The y-edges are untouched because no edge contains both points.
  have yd : y ∈ verts D := by
    obtain ⟨e,he,hye⟩ := mem_verts.mp (Finset.mem_sdiff.mp old).1
    have hnx : x ∉ e := fun h => nc e he h hye
    exact mem_verts.mpr ⟨e,mem_del.mpr ⟨he,by simpa using hnx⟩,hye⟩
  have byy : ¬ Available D y := by
    rintro ⟨T,hT,hyt⟩
    have lower := tau_le hT.1.of_del
    have upper := Finset.card_union_le T {x}
    rw [Finset.card_singleton,hT.2] at upper
    exact inc ⟨T ∪ {x},⟨hT.1.of_del,by omega⟩,
      Finset.mem_union_right _ (Finset.mem_singleton_self x),Finset.mem_union_left _ hyt⟩
  -- Residual slack is at most six. Since y needs four units on the
  -- support, a retained isolate would raise the total to at least seven.
  have cost := one_bad bd qd yd byy
  have size := Finset.card_sdiff_add_card_eq_card sub
  rw [Finset.card_singleton] at size
  have ground : verts D ⊆ verts E \ {x} :=
    LeafProof.ground_del (Finset.Subset.refl _) _
  have full : verts D = verts E \ {x} := Finset.eq_of_subset_of_card_le ground (by omega)
  obtain ⟨e,he,hxe,unique⟩ := LeafProof.unique_edge leaf
  have pair : (e.erase x).card = 2 := by
    have h := Finset.card_erase_add_one hxe
    rw [q.l3.card3 _ he] at h
    omega
  obtain ⟨a,b,ab,hab⟩ := Finset.card_eq_two.mp pair
  have endpoint (u : ℕ) (hu : u ∈ e.erase x) :
      u ∈ verts D ∧ u ≠ y ∧ ¬ Available D u := by
    obtain ⟨ux,hue⟩ := Finset.mem_erase.mp hu
    refine ⟨?_,fun eq => nc _ he hxe (eq ▸ hue),?_⟩
    · rw [full]
      exact Finset.mem_sdiff.mpr ⟨subset_verts he hue,fun h => ux (Finset.mem_singleton.mp h)⟩
    rintro ⟨T,hT,hut⟩
    have cover : IsTransversal E T := by
      intro f hf
      by_cases hxf : x ∈ f
      · rw [unique f hf hxf]
        exact ⟨u,Finset.mem_inter.mpr ⟨hue,hut⟩⟩
      exact hT.1 f (mem_del.mpr ⟨hf,by simpa using hxf⟩)
    have hi := tau_le cover
    rw [hT.2] at hi
    omega
  obtain ⟨ad,ay,ba⟩ := endpoint a (by rw [hab]; simp)
  obtain ⟨bbd,byne,bb⟩ := endpoint b (by rw [hab]; simp)
  have nd : [a,b,y].Nodup := by simp [List.nodup_cons,ab,ay,byne]
  have budget := three_bad bd p4 qd ad bbd yd nd ba bb byy
  have vc := Finset.card_le_card ground
  omega

end Descent
