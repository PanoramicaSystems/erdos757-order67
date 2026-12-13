import ArcWing
/- Three-label deletion, adapted from CycleRoom.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys}
  {x y z w u v a b c d p q r t : ℝ} {e f g : link}

/-- Degree bound for the neighbours of a deleted point, including
nonneighbours. -/
theorem one_loss (ha : IsL3 H) (hne : x ≠ t) :
    deg H t ≤ deg (del H {x}) t + 1 := by
  by_cases h : (adjGraph H).Adj x t
  · exact (neighbor_loss ha h).le
  · rw [nonneighbor_loss hne h]; omega

theorem no_mem_del (he : e ∈ del H {x}) : x ∉ e :=
  Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp he).2

theorem degree_one (he : e ∈ H) (hx : x ∈ e) (hu : ∀ f ∈ H, x ∈ f → f = e) :
    deg H x = 1 := by
  unfold deg
  have h : H.filter (x ∈ ·) = {e} := by
    ext f
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu f h.1 h.2,fun h => h.symm ▸ ⟨he,hx⟩⟩
  rw [h,Finset.card_singleton]

theorem only_incident (dx : deg H x ≤ 1) (he : e ∈ H) (hx : x ∈ e)
    (hf : f ∈ H) (hx' : x ∈ f) : f = e :=
  Finset.card_le_one.mp (show (H.filter (x ∈ ·)).card ≤ 1 from dx)
    f (Finset.mem_filter.mpr ⟨hf,hx'⟩) e (Finset.mem_filter.mpr ⟨he,hx⟩)

noncomputable abbrev trim (H : sys) (x z : ℝ) := del (del H {z}) {x}
noncomputable abbrev room (H : sys) (x y z : ℝ) := del (trim H x z) {y}

theorem room_symm (H : sys) (x y z : ℝ) : room H x y z = room H z y x := by
  ext e
  simp only [room,trim,del,Finset.mem_filter]
  tauto

namespace Gap
variable (j : Gap H x y z)

theorem dropZ (j : Gap H x y z) : Peel H (del H {z}) j.s.M := j.s.root.peel j.R.arc.dx

theorem stillX (j : Gap H x y z) : deg (del H {z}) x = 3 := by
  rw [nonneighbor_loss j.ne.symm j.rev.far,j.L.arc.dx]

theorem stillY (j : Gap H x y z) : {y,j.L.a,j.R.a} ∈ trim H x z :=
  mem_del_of_not_mem (mem_del_of_not_mem j.mid.edge
    (j.mid.not_mem j.R.arc.dx j.R.arc.ne.symm)) (j.mid.not_mem j.L.arc.dx j.L.arc.ne.symm)

theorem onlyY (j : Gap H x y z) (he : e ∈ trim H x z) (hy : y ∈ e) :
    e = {y,j.L.a,j.R.a} := by
  have h := del_subset _ _ he
  rcases j.middle (del_subset _ _ h) hy with ht | ht | ht
  · exact ht
  · exact (no_mem_del he (by rw [ht]; simp)).elim
  · exact (no_mem_del h (by rw [ht]; simp)).elim

theorem degY (j : Gap H x y z) : deg (trim H x z) y = 1 :=
  degree_one j.stillY (by simp) (fun _ he hy => j.onlyY he hy)

theorem roomSub (H : sys) (x y z : ℝ) : room H x y z ⊆ del H {z} :=
  Finset.Subset.trans (del_subset _ _) (del_subset _ _)

theorem rmSub (H : sys) (x y z : ℝ) : room H x y z ⊆ H :=
  Finset.Subset.trans (roomSub H x y z) (del_subset _ _)

theorem m_eq (j : Gap H x y z) :
    (room H x y z).card + 4 = (del H {z}).card := by
  have h1 := card_eq_card_del_add_deg (del H {z}) x
  have h2 := card_eq_card_del_add_deg (trim H x z) y
  rw [j.degY] at h2
  rw [j.stillX] at h1
  unfold room trim at *
  omega

theorem m_small (j : Gap H x y z) : (room H x y z).card + 7 = H.card := by
  have h := j.dropZ.size
  have h' := j.m_eq
  omega

theorem allowed (j : Gap H x y z) : Allowed (room H x y z) :=
  j.s.root.a.mono (rmSub _ _ _ _)

theorem noX (he : e ∈ room H x y z) : x ∉ e :=
  no_mem_del (del_subset _ _ he)

theorem noA (j : Gap H x y z) (he : e ∈ room H x y z) : j.L.a ∉ e := by
  intro ha
  have hh := j.L.outside
  have hn := hh.not_core j.mid.dx j.L.arc.ne (e := {y,j.L.a,j.R.a}) (by simp)
  rcases eq_of_two_of_deg hh.da.le hh.edge j.mid.edge (by simp) (by simp) hn
    (rmSub _ _ _ _ he) ha with h|h
  · exact noX he (by rw [h]; simp)
  · exact no_mem_del he (by rw [h]; simp)

theorem noB (j : Gap H x y z) (he : e ∈ room H x y z) : j.R.a ∉ e :=
  j.rev.noA (by rw [room_symm]; exact he)

theorem outsideRoom (j : Gap H x y z) (ht : t ∈ verts (room H x y z)) :
    t ≠ x ∧ t ≠ y ∧ t ≠ j.L.a ∧ t ≠ j.R.a := by
  obtain ⟨e,he,hte⟩ := in_verts_iff.mp ht
  exact ⟨fun h => noX he (h ▸ hte), fun h => no_mem_del he (h ▸ hte),
    fun h => j.noA he (h ▸ hte), fun h => j.noB he (h ▸ hte)⟩

theorem n_le (j : Gap H x y z) :
    (verts (room H x y z)).card + 4 ≤ (verts (del H {z})).card := by
  let T : link := insert x {y,j.L.a,j.R.a}
  have hx := j.mid.not_mem j.L.arc.dx j.L.arc.ne.symm
  have h4 : T.card = 4 := by
    rw [Finset.card_insert_of_notMem hx,j.s.L.card3 _ j.mid.edge]
  have ht : T ⊆ verts (del H {z}) := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨mem_verts_of_deg_pos (by rw [j.stillX]; decide),
      edge_subset_verts (del_subset _ _ j.stillY)⟩
  have hd : Disjoint (verts (room H x y z)) T := by
    apply Finset.disjoint_left.mpr
    intro w hw
    obtain ⟨a,b,c,d⟩ := j.outsideRoom hw
    simp [T,a,b,c,d]
  have h := Finset.card_le_card (Finset.union_subset
    (verts_mono (roomSub H x y z)) ht)
  rwa [Finset.card_union_of_disjoint hd,h4] at h

theorem keepsDegree (j : Gap H x y z) (ht : t ∉ ({y,j.L.a,j.R.a} : link)) :
    deg (room H x y z) t = deg (trim H x z) t := by
  unfold deg
  congr 1
  ext f
  simp only [room,Finset.mem_filter]
  exact ⟨fun h => ⟨del_subset _ _ h.1,h.2⟩,
    fun h => ⟨mem_del_of_not_mem h.1 (fun hy => ht ((j.onlyY h.1 hy) ▸ h.2)),h.2⟩⟩

end Gap

#print axioms Gap.m_small
end PA757.Review.Psi.Rings

