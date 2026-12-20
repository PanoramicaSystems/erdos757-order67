import Leaf
import Attach

/-!
Two distinct supported vertices omitted by every minimum transversal cost at
least six units of slack. Deleting edges containing both before adding the
leaf treats adjacent and nonadjacent vertices uniformly.
-/

namespace Descent
open Liu757 OpenProblemsLab.HY

theorem two_bad
    (bound : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
    (prop4 : PropFour ℕ) {E : Family ℕ} {x y : ℕ}
    (q : InQ E) (hx : x ∈ verts E) (hy : y ∈ verts E) (ne : x ≠ y)
    (bx : ¬ Available E x) (byy : ¬ Available E y) :
    9 * τ E + 6 ≤ 3 * (verts E).card + E.card := by
  let p := (verts E).sup id + 1
  have hp : p ∉ verts E := by
    intro hm
    have h : p ≤ (verts E).sup id := Finset.le_sup (f := id) hm
    exact Nat.not_succ_le_self _ h
  let F := E.filter (fun e => ¬ (x ∈ e ∧ y ∈ e))
  have sub : F ⊆ E := Finset.filter_subset _ _
  let J : Family ℕ := insert {p,x,y} F
  have qJ : InQ J := by
    refine leafQ (q.mono sub) (fun h => hp (verts_mono sub h))
      (fun h => hp (h.symm ▸ hx)) (fun h => hp (h.symm ▸ hy)) ne ?_
    exact fun _ he hxe hye => (Finset.mem_filter.mp he).2 ⟨hxe,hye⟩
  -- The new vertex occurs only in the new edge.
  have leaf : deg J p = 1 := by
    have hf : F.filter (fun e => p ∈ e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨hef,hpe⟩ := Finset.mem_filter.mp he
      exact hp (subset_verts (sub hef) hpe)
    simp [deg, J, Finset.filter_insert, hf]
  -- Identifying p with x sends every transversal of J to a transversal
  -- of E meeting {x,y}, without increasing its size.
  have growth : τ E < τ J := by
    obtain ⟨T,hT⟩ := qJ.clean.opt
    let f (z : ℕ) := if z = p then x else z
    let U := T.image f
    have hit : x ∈ U ∨ y ∈ U := by
      obtain ⟨z,hz⟩ := hT.1 {p,x,y} (Finset.mem_insert_self ..)
      obtain ⟨hze,hzt⟩ := Finset.mem_inter.mp hz
      have hzu : f z ∈ U := Finset.mem_image_of_mem f hzt
      by_cases hzp : z = p
      · exact Or.inl (by simpa [f,hzp] using hzu)
      have hz' : z ∈ U := by simpa [f,hzp] using hzu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hze
      rcases hze.resolve_left hzp with h|h
      · exact Or.inl (h ▸ hz')
      · exact Or.inr (h ▸ hz')
    have cover : IsTransversal E U := by
      intro e he
      by_cases both : x ∈ e ∧ y ∈ e
      · rcases hit with h|h
        · exact ⟨x,Finset.mem_inter.mpr ⟨both.1,h⟩⟩
        · exact ⟨y,Finset.mem_inter.mpr ⟨both.2,h⟩⟩
      have hef : e ∈ F := Finset.mem_filter.mpr ⟨he,both⟩
      obtain ⟨z,hz⟩ := hT.1 e (Finset.mem_insert_of_mem hef)
      obtain ⟨hze,hzt⟩ := Finset.mem_inter.mp hz
      have hzp : z ≠ p := fun h => hp (h ▸ subset_verts he hze)
      have hz' : f z ∈ U := Finset.mem_image_of_mem f hzt
      exact ⟨z,Finset.mem_inter.mpr ⟨hze,by simpa [f,hzp] using hz'⟩⟩
    have hc : U.card ≤ τ J := Finset.card_image_le.trans_eq hT.2
    by_contra! hle
    have hm : Minimum E U := ⟨cover,(hc.trans hle).antisymm (tau_le cover)⟩
    exact hit.elim (fun h => bx ⟨U,hm,h⟩) (fun h => byy ⟨U,hm,h⟩)
  have vsub : verts J ⊆ insert p (verts E) := by
    intro z hz
    obtain ⟨e,he,hze⟩ := mem_verts.mp hz
    rcases Finset.mem_insert.mp he with rfl|hef
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hze
      rcases hze with rfl|rfl|rfl
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem hx
      · exact Finset.mem_insert_of_mem hy
    exact Finset.mem_insert_of_mem (subset_verts (sub hef) hze)
  have vc := (Finset.card_le_card vsub).trans (Finset.card_insert_le ..)
  have mc : J.card ≤ E.card + 1 :=
    (Finset.card_insert_le _ F).trans (Nat.succ_le_succ (Finset.card_le_card sub))
  have strict : 9 * τ J < 3 * (verts J).card + J.card :=
    Nat.lt_of_not_ge (fun h => tight_no_leaf bound prop4 qJ h p leaf)
  omega

end Descent
