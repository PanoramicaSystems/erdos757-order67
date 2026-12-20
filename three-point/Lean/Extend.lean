import Frame
import Low
import Attach

/-!
Extending the upper part of a path. The old boundary point b becomes internal,
while c and its sibling v form the new boundary.
-/

namespace Descent
open Liu757 OpenProblemsLab.HY

private theorem hits_step {F : Fam} {b c v : ℕ} {T : Pts} :
    IsTransversal (insert {b,c,v} F) T ↔
      IsTransversal F T ∧ (b ∈ T ∨ c ∈ T ∨ v ∈ T) := by
  constructor
  · intro h
    refine ⟨h.mono (Finset.subset_insert ..), ?_⟩
    obtain ⟨x, hx⟩ := h _ (Finset.mem_insert_self ..)
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
    grind
  · rintro ⟨h, hh⟩ e he
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases hh with hb | hc | hv
      · exact ⟨b, Finset.mem_inter.mpr ⟨by simp, hb⟩⟩
      · exact ⟨c, Finset.mem_inter.mpr ⟨by simp, hc⟩⟩
      · exact ⟨v, Finset.mem_inter.mpr ⟨by simp, hv⟩⟩
    exact h e he

private theorem step_sep {R : Fam} {L : Pts} {b c v : ℕ}
    (hr : Disjoint (insert b L) (verts R)) (bl : b ∉ L) (cl : c ∉ L) (vl : v ∉ L) :
    Disjoint L (verts (insert {b,c,v} R)) := by
  rw [verts, Finset.biUnion_insert]
  exact Finset.disjoint_union_right.mpr
    ⟨by simp [bl, cl, vl], (Finset.disjoint_insert_left.mp hr).2⟩

private theorem step_avoid {A : ℕ → Fam} {L S : Pts} (f : Frame A L S) {b c v : ℕ}
    (bl : b ∉ L) (bs : b ∉ S) (vl : v ∉ L) (vs : v ∉ S) (cl : c ∉ L) (cs : c ∉ S)
    {R : Fam} (hr : Disjoint (insert b L) (verts R))
    (low : ∀ x ∈ insert c (insert v S), deg R x ≤ 1) (t : Fin 3) (g : Fin 9 → ℕ)
    (hg : Function.Injective g) (hb : Block.edges g t ⊆ A b ∪ insert {b,c,v} R)
    (hi : Inc (A b ∪ insert {b,c,v} R) (Block.inside g) = Block.edges g t) :
    Block.edges g t ⊆ R ∧ Disjoint (Block.inside g) (insert c (insert b L ∪ insert v S)) := by
  have br := (Finset.disjoint_insert_left.mp hr).1
  have oldLow : ∀ x ∈ insert b S, deg (insert {b,c,v} R) x ≤ 1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · subst x
      have hn : R.filter (b ∈ ·) = ∅ := Finset.filter_eq_empty_iff.mpr
        (fun _ he hbe => br (subset_verts he hbe))
      simp [deg, Finset.filter_insert, hn]
    · have hn : x ∉ ({b,c,v} : Pts) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        grind
      unfold deg
      rw [Finset.filter_insert, ite_eq_right hn]
      exact low x (by simp [h])
  obtain ⟨base, ext⟩ := f.avoid b bl bs _ (step_sep hr bl cl vl) oldLow t g hg hb hi
  -- Restrict to the part containing the entire base. This also retains
  -- intactness, so the low-degree argument needs no bound on deg (A b) b.
  have intact : Inc (insert {b,c,v} R) (Block.inside g) = Block.edges g t := by
    refine Finset.Subset.antisymm ?_ (Block.removable hg base).contact
    intro e he
    obtain ⟨hem, hnd⟩ := mem_inc.mp he
    rw [← hi]
    exact mem_inc.mpr ⟨Finset.mem_union_right _ hem, hnd⟩
  have notBase : ({b,c,v} : Pts) ∉ Block.edges g t := by
    intro h
    apply (Finset.disjoint_insert_right.mp ext).1
    refine low_all hg base intact h ?_ (Finset.mem_insert_self ..)
    intro x hx
    rcases Finset.mem_insert.mp hx with hxb | hcv
    · exact (oldLow x (by simp [hxb])).trans (by decide)
    have hxr := low x (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcv ⊢
      exact hcv.imp_right Or.inl)
    unfold deg
    rw [Finset.filter_insert, ite_eq_left hx]
    exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ hxr)
  have hdis : Disjoint (Block.inside g) ({b,c,v} : Pts) := by
    by_contra hn
    apply notBase
    rw [← intact]
    exact mem_inc.mpr ⟨Finset.mem_insert_self .., fun h => hn h.symm⟩
  refine ⟨fun _ he => (Finset.mem_insert.mp (base he)).resolve_left
    (fun h => notBase (h ▸ he)), ?_⟩
  simp only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right,
    Finset.disjoint_union_right] at ext hdis ⊢
  exact ⟨hdis.2.1, ⟨ext.1, ext.2.1⟩, hdis.2.2, ext.2.2⟩

theorem Frame.extend {A : ℕ → Fam} {L S : Pts} (f : Frame A L S)
    {b v : ℕ} (bl : b ∉ L) (bs : b ∉ S) (vl : v ∉ L) (vs : v ∉ S) (bv : b ≠ v) :
    Frame (fun c => A b ∪ ({{b,c,v}} : Fam)) (insert b L) (insert v S) := by
  simp only [Finset.union_singleton]
  constructor
  · exact Finset.disjoint_insert_left.mpr
      ⟨by simp [bv, bs], Finset.disjoint_insert_right.mpr ⟨vl, f.sep⟩⟩
  · exact f.size.trans (Finset.card_le_card (Finset.subset_insert ..))
  · intro c _ _
    have h : verts (insert {b,c,v} (A b)) = {b,c,v} ∪ verts (A b) := by
      rw [verts, Finset.biUnion_insert]
      rfl
    rw [h, f.vertsA b bl bs]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    grind
  · intro c cl cs
    have hn : ({b,c,v} : Pts) ∉ A b := by
      intro he
      have hc := subset_verts he (show c ∈ ({b,c,v} : Pts) from by simp)
      rw [f.vertsA b bl bs] at hc
      simp only [Finset.mem_union, Finset.mem_insert] at cl cs hc
      grind
    rw [Finset.card_insert_of_notMem hn, f.count b bl bs, Finset.card_insert_of_notMem bl]
  · intro c _ _ e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact Finset.not_disjoint_iff.mpr ⟨b, by simp, by simp⟩
    exact fun h => f.privatePt b bl bs e he (h.mono_right (Finset.subset_insert ..))
  · intro c w T h
    simp only [hits_step] at h ⊢
    rcases h with ⟨h, hb | hw | hv⟩
    · exact Or.inl ⟨h, Or.inl hb⟩
    · right
      refine ⟨hw, ?_, Or.inr (Or.inl (Finset.mem_insert_self ..))⟩
      intro e he
      obtain ⟨x, hx⟩ := h _ he
      obtain ⟨hxe, hxt⟩ := Finset.mem_inter.mp hx
      exact ⟨x, Finset.mem_inter.mpr ⟨hxe, Finset.mem_insert_of_mem hxt⟩⟩
    exact Or.inl ⟨h, Or.inr (Or.inr hv)⟩
  · intro c cl cs R hq hr hp
    simp only [Finset.mem_insert, not_or] at cl cs
    have br := (Finset.disjoint_insert_left.mp hr).1
    rw [Finset.insert_union, ← Finset.union_insert]
    apply f.valid b bl bs _ (leafQ hq br (Ne.symm cl.1) bv cs.1 (fun e he hc =>
      (Finset.disjoint_insert_right.mp (hp e he hc)).1)) (step_sep hr bl cl.2 vl)
    intro e he hb
    rcases Finset.mem_insert.mp he with rfl | he
    · simp [bs, cs.2, vs]
    exact (br (subset_verts he hb)).elim
  · intro c cl cs R hr low t g hg hb hi
    simp only [Finset.mem_insert, not_or] at cl cs
    rw [Finset.insert_union, ← Finset.union_insert] at hb hi
    exact step_avoid f bl bs vl vs cl.2 cs.2 hr low t g hg hb hi
  · intro c cl _ R hr hsize hdeg
    simp only [Finset.mem_insert, not_or] at cl
    rw [Finset.insert_union, ← Finset.union_insert] at hdeg ⊢
    exact f.split b bl bs _ (step_sep hr bl cl.2 vl)
      (hsize.trans (Finset.card_le_card (Finset.subset_insert ..))) hdeg

end Descent
