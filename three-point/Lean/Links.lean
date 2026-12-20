import Grounds
import Lifts

/-!
The two remaining edges at y. When the intact block in the lower family
is put back into H, at least one of these edges must meet its interior.
-/

namespace Descent.Window
open Liu757 OpenProblemsLab.HY

theorem links {H : Fam} (p : Window H) (hd : deg p.G p.y = 2) :
    ∃ E J : Pts, Inc p.G {p.y} = {insert p.y E, insert p.y J} ∧
      E ≠ J ∧ p.y ∉ E ∧ p.y ∉ J := by
  have hc : (Inc p.G {p.y}).card = 2 := by
    have he : Inc p.G {p.y} = p.G.filter (p.y ∈ ·) := by
      ext e
      simp [mem_inc]
    rw [he]
    exact hd
  obtain ⟨e, j, hne, heq⟩ := Finset.card_eq_two.mp hc
  have mem_y (a : Pts) (ha : a ∈ Inc p.G {p.y}) : p.y ∈ a := by
    simpa using (mem_inc.mp ha).2
  have he := mem_y e (by rw [heq]; simp)
  have hj := mem_y j (by rw [heq]; simp)
  refine ⟨e.erase p.y, j.erase p.y, ?_, ?_, Finset.notMem_erase _ _, Finset.notMem_erase _ _⟩
  · rw [Finset.insert_erase he, Finset.insert_erase hj, heq]
  intro h
  apply hne
  exact (Finset.insert_erase he).symm.trans
    ((congrArg (insert p.y) h).trans (Finset.insert_erase hj))

theorem touches {H : Fam} (p : Window H) (bare : Bare H) {t : Fin 3} {g : Fin 9 → ℕ}
    (hg : Function.Injective g) (hb : Block.edges g t ⊆ p.lower)
    (hi : Inc p.lower (Block.inside g) = Block.edges g t)
    (ha : Disjoint (Block.inside g) (insert p.w (p.L ∪ p.S)))
    {E J : Pts} (hy : Inc p.G {p.y} = {insert p.y E, insert p.y J}) :
    ¬Disjoint (E ∪ J) (Block.inside g) := by
  intro hmiss
  have hr := Block.removable hg hb
  have hground := hr.used.trans p.lower_v
  have hG := hground.trans p.ground_sub
  have bn : p.b ∉ Block.inside g := fun h => p.bg (hG h)
  have cn : p.c ∉ Block.inside g := fun h => p.cg (hG h)
  have dn : p.d ∉ Block.inside g := fun h => p.dg (hG h)
  have yn : p.y ∉ Block.inside g := fun h => Finset.notMem_erase _ _ (hground h)
  have vn := LeafProof.outside hg hb p.live
  obtain ⟨wn, side⟩ := Finset.disjoint_insert_right.mp ha
  have frame : Disjoint (verts (p.A p.b)) (Block.inside g) := by
    rw [p.frame.vertsA p.b p.bl p.bs]
    exact Finset.disjoint_insert_left.mpr ⟨bn, side.symm⟩
  -- Only the last path edge could add a contact, at z.
  have hsub : Inc H (Block.inside g) ⊆ insert {p.d,p.y,p.z} (Block.edges g t) := by
    intro e he
    obtain ⟨he, hit⟩ := mem_inc.mp he
    rw [p.shape] at he
    rcases Finset.mem_union.mp he with he | he
    · exact (hit (frame.mono_left (subset_verts he))).elim
    rcases Finset.mem_insert.mp he with rfl | he
    · exact (hit (by simp [bn, cn, vn])).elim
    rcases Finset.mem_insert.mp he with rfl | he
    · exact (hit (by simp [cn, dn, wn])).elim
    rcases Finset.mem_insert.mp he with rfl | he
    · exact Finset.mem_insert_self ..
    by_cases hdel : Disjoint e {p.y}
    · apply Finset.mem_insert_of_mem
      rw [← hi]
      exact mem_inc.mpr ⟨mem_del.mpr ⟨he, hdel⟩, hit⟩
    have hedge : e ∈ Inc p.G {p.y} := mem_inc.mpr ⟨he, hdel⟩
    rw [hy, Finset.mem_insert, Finset.mem_singleton] at hedge
    obtain ⟨hE, hJ⟩ := Finset.disjoint_union_left.mp hmiss
    rcases hedge with rfl | rfl
    · exact (hit (Finset.disjoint_insert_left.mpr ⟨yn, hE⟩)).elim
    · exact (hit (Finset.disjoint_insert_left.mpr ⟨yn, hJ⟩)).elim
  have h8 := bare t g hg (hb.trans (p.lower_sub.trans p.gsub))
  have h7 := (Finset.card_le_card hsub).trans (Finset.card_insert_le ..)
  rw [hr.six] at h7
  omega

end Descent.Window
