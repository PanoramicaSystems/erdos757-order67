import ArcMarks
/- The deletion loses exactly five points and no eligible position.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys} {x y z w u v a b c d p q r t : ℝ} {e f g T : link}
namespace Gap
variable (j : Gap H x y z)
include j

theorem border_room (he : e ∈ del H {z}) (no : e ∉ room H x y z) (te : t ∈ e) :
    t ∈ insert x ({y,j.L.a,j.R.a}:link) ∨ t ∈ j.L.anchors := by
  rcases j.lost he no with rfl|rfl|rfl|rfl <;>
    simp only [Wing.anchors,Wing.P,Wing.Q,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton] at te ⊢ <;> tauto

theorem lost_set :
    verts (del H {z}) \ verts (room H x y z) = insert x ({y,j.L.a,j.R.a}:link) := by
  ext t
  constructor
  · intro ht
    obtain ⟨ht,no⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨e,he,te⟩ := in_verts_iff.mp ht
    exact (j.border_room he (fun hh => no (mem_verts_of_mem hh te)) te).resolve_right
      (fun h => no (j.survives h))
  intro ht
  refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
  · rcases Finset.mem_insert.mp ht with eq|h
    · rw [eq];exact mem_verts_of_deg_pos (by rw [j.stillX];decide)
    exact edge_subset_verts (del_subset _ _ j.stillY) h
  intro h
  obtain ⟨a,b,c,d⟩ := j.outsideRoom h
  simp [a,b,c,d] at ht

theorem n_eq : (verts (room H x y z)).card + 5 = (verts H).card := by
  have n := Finset.card_sdiff_add_card_eq_card (verts_mono (roomSub H x y z))
  rw [j.lost_set,Finset.card_insert_of_notMem (j.mid.not_mem j.L.arc.dx j.L.arc.ne.symm),
    j.s.L.card3 _ j.mid.edge] at n
  have := j.dropZ.verts_eq
  omega

theorem keeps (h : Eligible H t) : t ∈ verts (room H x y z) := by
  have dt := h.low
  have hz : t ∈ verts (del H {z}) := by
    rw [j.s.root.after_one]
    exact Finset.mem_erase.mpr ⟨by intro eq;rw [eq,j.R.arc.dx] at dt;omega,h.mem⟩
  by_contra hn
  have ht := Finset.mem_sdiff.mpr ⟨hz,hn⟩
  rw [j.lost_set] at ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|eq|eq
  · have := j.L.arc.dx;omega
  · have := j.mid.dx;omega
  · exact j.s.not_eligible (j.mid.ordinary j.s) (eq ▸ h)
  exact j.s.not_eligible (j.mid.flip.ordinary j.s) (eq ▸ h)

theorem pack : J H ≤ J (room H x y z) := by
  obtain ⟨T,ht,sz⟩ := best H
  have sub : T ⊆ verts (room H x y z) := fun _ h => j.keeps (ht.yes _ h)
  have g := ht.restrict (rmSub H x y z)
  rw [Finset.inter_eq_left.mpr sub] at g
  exact sz ▸ g.le

theorem margin : (room H x y z).card + 7 ≤ j.s.M := j.m_small.trans_le j.s.root.m
theorem low : LowMarks (room H x y z) j.L.marks :=
  fun _ _ h => j.degreeUpper (j.L.marked.mp h)
end Gap

#print axioms Gap.pack
end PA757.Review.Psi.Rings

