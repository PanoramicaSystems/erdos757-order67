module

public import CycleForced
public import CycleCount

/-! Pan Arabica Systems. Completion of the cycle argument. -/
@[expose] public section
open E757
namespace PA757.Cycles
variable {α : Type*} [DecidableEq α] {H : System α}
  {x y z w u v a b c d p q r t : α} {e f g : Finset α}

namespace Gap
variable [Infinite α]

theorem qAndK (j : Gap H x y z) (hl : Low α H.card (H.card+1)) :
    deg j.rest j.R.p = 1 ∧ j.R.h ∈ isolates j.rest {j.R.p} := by
  have hq := j.bothP hl (j.qInP hl)
  obtain ⟨e,he,hqe⟩ := in_verts_iff.mp hq
  obtain ⟨a,ha,-⟩ := j.rev.ph hl
  change {j.R.p,j.R.h,a} ∈ room H z y x at ha
  rw [room_symm] at ha
  have heq := leaf_only (j.qLeaf hl) ha (by simp) (del_subset _ _ he) hqe
  have hk : j.R.h ∈ e := by rw [heq]; simp
  have d := deg_mono (del_subset (room H x y z) {j.L.p})
  have dh : deg (room H x y z) j.R.h = 1 := by
    rw [room_symm]
    exact j.rev.leafH
  have dh' : deg j.rest j.R.h = 1 := le_antisymm ((d _).trans dh.le)
    (one_le_deg (mem_verts_of_mem he hk))
  exact ⟨le_antisymm ((d _).trans (j.qLeaf hl).le) (one_le_deg hq),
    leaf_isolated dh' he hk hqe (unequal_deg j.R.dp j.R.outside.db).symm⟩

theorem impossible (j : Gap H x y z) (hl : Low α H.card (H.card+1)) : False := by
  obtain ⟨-,hk,hu⟩ := j.forced hl
  obtain ⟨hd,hk'⟩ := j.qAndK hl
  have hm := j.rest_m
  have hc := connected_of_ncomp j.rest_allowed.inA hk
  have hq := j.qInP hl
  have hs := Finset.card_pos.mpr (show (isolates j.rest {j.R.p}).Nonempty from ⟨_,hk'⟩)
  obtain ⟨h0,h1,h2⟩ := j.s.root.earlier.bad_del j.rest_allowed hc j.rest_suff
    (by omega) (j.bothP hl hq) (j.unavailable hl hq)
  omega

end Gap


theorem Frame.square [Infinite α] (s : Frame H) (hl : Low α H.card (H.card+1)) :
    Square H := by
  intro x y z h k hne
  by_contra hn
  obtain ⟨L⟩ := s.wing h
  obtain ⟨R⟩ := s.wing k.rev
  exact Gap.impossible ⟨s,L,R,hne,hn⟩ hl

theorem Frame.impossible [Infinite α] (s : Frame H) (hl : Low α H.card (H.card+1)) :
    False :=
  s.no_square (s.square hl)

end PA757.Cycles

