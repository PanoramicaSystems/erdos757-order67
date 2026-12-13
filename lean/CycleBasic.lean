module

public import CycleAPI
public import Deletion

/-!
Pan Arabica Systems, private research formalization, 2026-12-12.
Section 9. Incidences on the 2-regular part of a least counterexample.
-/
@[expose] public section

open E757
namespace PA757.Cycles

variable {α : Type*} [DecidableEq α] {H : System α}
  {x y z v w a b c d p : α} {e f g : Finset α}

theorem neighbor_loss (ha : IsL3 H) (had : (adjGraph H).Adj x y) :
    deg H y = deg (del H {x}) y + 1 := by
  obtain ⟨hne, e, he, hx, hy⟩ := adj_iff_incident.mp had
  have hh : (H \ del H {x}).filter (y ∈ ·) = {e} := by
    ext f
    rw [Finset.mem_filter,Finset.mem_singleton,Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hf,hf'⟩,hyf⟩
      have hxf : x ∈ f := by
        by_contra hn
        exact hf' (mem_del_of_not_mem hf hn)
      exact eq_of_two_common ha hf he hne hxf hyf hx hy
    · rintro rfl
      exact ⟨⟨he, fun h => Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp h).2 hx⟩,hy⟩
  rw [deg_split (del_subset H {x}) y]
  have hh' : deg (H \ del H {x}) y = 1 := by unfold deg; rw [hh,Finset.card_singleton]
  rw [hh']

theorem nonneighbor_loss (hne : x ≠ y) (had : ¬ (adjGraph H).Adj x y) :
    deg (del H {x}) y = deg H y := by
  unfold deg
  congr 1
  ext f
  simp only [del, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1, Finset.disjoint_singleton_right.mpr fun hx =>
      had (adj_iff_incident.mpr ⟨hne, f, h.1, hx, h.2⟩)⟩,h.2⟩⟩

omit [DecidableEq α] in
theorem inc (he : e ∈ H) (hx : x ∈ e) (hy : y ∈ e) (h : x ≠ y) :
    (adjGraph H).Adj x y :=
  adj_iff_incident.mpr ⟨h, e, he, hx, hy⟩

theorem unequal_deg (dx : deg H x = 3) (dy : deg H y = 2) : x ≠ y := by
  rintro rfl
  omega

structure Frame (H : System α) : Prop where
  root : Minimum H
  minD : ∀ {x}, x ∈ verts H → 2 ≤ deg H x
  opp : Opposite H
  atMost : AtMostTwo H
  no222 : No222 H
  sep : SeparateLeaves H
  drop : CubicDeletion H

structure Outer (H : System α) (x a b : α) : Prop where
  edge : {x,a,b} ∈ H
  dx : deg H x = 3
  da : deg H a = 2
  db : deg H b = 2

theorem Frame.L (s : Frame H) : IsL3 H := s.root.allowed.inA.1
theorem Frame.sd (s : Frame H) (x : α) : deg H x ≤ 3 := s.root.allowed.subcubic x

theorem Frame.degs (s : Frame H) (he : e ∈ H) (hx : x ∈ e) :
    deg H x = 2 ∨ deg H x = 3 := by
  have h := s.minD (mem_verts_of_mem he hx)
  have k := s.sd x
  omega

theorem Outer.flip (h : Outer H x a b) : Outer H x b a := by
  exact ⟨mem_of_perm h.edge (by intro; tauto), h.dx,h.db,h.da⟩

theorem Outer.ax (h : Outer H x a b) : (adjGraph H).Adj x a :=
  inc h.edge (by simp) (by simp) (unequal_deg h.dx h.da)

theorem Outer.not_mem (h : Outer H x a b) (dy : deg H y = 3) (hy : x ≠ y) :
    y ∉ ({x,a,b} : Finset α) := by
  simp [hy.symm, unequal_deg dy h.da, unequal_deg dy h.db]

theorem Outer.not_core (h : Outer H x a b) (dy : deg H y = 3) (hy : x ≠ y)
    (hye : y ∈ e) : ({x,a,b} : Finset α) ≠ e :=
  fun he => h.not_mem dy hy (he.symm ▸ hye)

theorem Frame.label (s : Frame H) (dv : deg H v = 2) (he : e ∈ H) (hv : v ∈ e) :
    ∃ x a, e = {x,v,a} ∧ Outer H x v a := by
  obtain ⟨x,a,hvx,hva,hxa,rfl⟩ := exists_eq_triple (s.L.card3 _ he) hv
  obtain ⟨f,hf,hvf,hne⟩ := exists_other_edge dv he hv
  obtain ⟨c,d,hvc,hvd,hcd,rfl⟩ := exists_eq_triple (s.L.card3 _ hf) hvf
  have lim : deg H x = 3 → deg H a ≠ 3 := by
    intro dx
    rcases s.degs hf (show c ∈ _ by simp) with dc | dc
    · have dd := (s.degs hf (show d ∈ _ by simp)).resolve_left (s.no222 hf dv dc)
      have he' : ({v,c,d} : Finset α) = {v,d,c} := by apply tri_eq_of_perm; intro; tauto
      rw [he'] at hf hne
      exact s.atMost dv he hf hne.symm dx dd
    · exact s.atMost dv he hf hne.symm dx dc
  rcases s.degs he (show x ∈ _ by simp) with dx | dx
  · have da := (s.degs he (show a ∈ _ by simp)).resolve_left (s.no222 he dv dx)
    exact ⟨a,x,by apply tri_eq_of_perm; intro; tauto,
      mem_of_perm he (by intro; tauto), da, dv, dx⟩
  · have da := (s.degs he (show a ∈ _ by simp)).resolve_right (lim dx)
    exact ⟨x,a,by apply tri_eq_of_perm; intro; tauto,
      mem_of_perm he (by intro; tauto), dx, dv, da⟩

end PA757.Cycles
