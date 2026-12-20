import Origins
import Base
import Closing

/-!
# Joining the three arms and the pencil

The support gap separates every pair of distinct leaves. Thus the three
new arm triples can be peeled individually. Their fresh tips do not form
an old edge, so the pencil attachment applies.
-/

namespace Descent

open Liu757 OpenProblemsLab.HY

variable {R : Fam} {h k j i x y z u v a b c d : ℕ}

namespace Join

private theorem supported (leaves : ∀ l ∈ ({u,v,a,b,c,d} : Pts), deg R l = 1) :
    ({u,v,a,b,c,d} : Pts) ⊆ verts R := by
  intro l hl
  have hp : 0 < deg R l := by rw [leaves l hl]; decide
  obtain ⟨e,he⟩ := Finset.card_pos.mp hp
  exact mem_verts.mpr ⟨e,Finset.mem_filter.mp he⟩

private theorem clear {w : ℕ} (hw : w ∉ verts R) (hx : w ≠ x)
    (hu : w ≠ u) (hv : w ≠ v) : w ∉ verts (insert {x,u,v} R) := by
  intro hm
  obtain ⟨e,he,hwe⟩ := mem_verts.mp hm
  rcases Finset.mem_insert.mp he with rfl|he
  · simp [hx,hu,hv] at hwe
  exact hw (subset_verts he hwe)

/-- Freshness at each attachment, in reverse insertion order. -/
private theorem stage (leaves : ∀ l ∈ ({u,v,a,b,c,d} : Pts), deg R l = 1)
    (nd : [h,k,j,i,x,y,z].Nodup) (fresh : Disjoint {h,k,j,i,x,y,z} (verts R)) :
    x ∉ verts (insert {y,a,b} (insert {z,c,d} R)) ∧
    y ∉ verts (insert {z,c,d} R) ∧ z ∉ verts R ∧
    Disjoint {h,k,j,i} (verts (arms R x y z u v a b c d)) := by
  have hx : x ∉ verts R := Finset.disjoint_left.mp fresh (by simp)
  have hy : y ∉ verts R := Finset.disjoint_left.mp fresh (by simp)
  have hz : z ∉ verts R := Finset.disjoint_left.mp fresh (by simp)
  have fx : x ∉ ({u,v,a,b,c,d} : Pts) := fun hm => hx (supported leaves hm)
  have fy : y ∉ ({u,v,a,b,c,d} : Pts) := fun hm => hy (supported leaves hm)
  simp [List.nodup_cons] at nd
  simp at fx fy
  refine ⟨clear (clear hx ?_ ?_ ?_) ?_ ?_ ?_, clear hy ?_ ?_ ?_, hz, ?_⟩
  all_goals try grind
  rw [arms_verts leaves]
  simp at fresh ⊢
  grind

private theorem apart {E : Fam} (hf : Disjoint {h,k,j,i} (verts E)) :
    Disjoint (pencil h k j i x y z) E := by
  apply Finset.disjoint_left.mpr
  intro e he hR
  have hm : ¬ Disjoint e ({h,k,j,i} : Pts) := by
    simp only [pencil,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl <;> simp
  exact hm (hf.symm.mono_left (subset_verts hR))

end Join

/-- Neither collisions among old neighbours nor any additional conditions
on the location of the six old leaves are needed for these counts. -/
theorem join_counts (leaves : ∀ l ∈ ({u,v,a,b,c,d} : Pts), deg R l = 1)
    (nd : [h,k,j,i,x,y,z].Nodup) (fresh : Disjoint {h,k,j,i,x,y,z} (verts R)) :
    (verts (pencil h k j i x y z ∪ arms R x y z u v a b c d)).card = (verts R).card + 7 ∧
    (pencil h k j i x y z ∪ arms R x y z u v a b c d).card = R.card + 7 := by
  obtain ⟨hx,hy,hz,hf⟩ := Join.stage leaves nd fresh
  constructor
  · have hv : verts (pencil h k j i x y z ∪ arms R x y z u v a b c d) =
        ({h,k,j,i,x,y,z} : Pts) ∪ verts R := by
      rw [verts_union,Attach.pencil_verts,arms_verts leaves]
      ext l
      simp
    have hc : ({h,k,j,i,x,y,z} : Pts).card = 7 := by
      simpa using List.toFinset_card_of_nodup nd
    rw [hv,Finset.card_union_of_disjoint fresh,hc,Nat.add_comm]
  · have new {F : Fam} {p q r : ℕ} (hp : p ∉ verts F) : ({p,q,r} : Pts) ∉ F :=
      fun he => hp (subset_verts he (Finset.mem_insert_self ..))
    rw [Finset.card_union_of_disjoint (Join.apart hf),Attach.pencil_card nd]
    unfold arms
    rw [Finset.card_insert_of_notMem (new hx), Finset.card_insert_of_notMem (new hy),
        Finset.card_insert_of_notMem (new hz)]
    omega

/-- The fresh pencil and arms preserve membership in Q. -/
theorem joinQ (hq : InQ R) (gap : (verts R).card = R.card + 2)
    (leaves : ∀ l ∈ ({u,v,a,b,c,d} : Pts), deg R l = 1)
    (old : [u,v,a,b,c,d].Nodup) (nd : [h,k,j,i,x,y,z].Nodup)
    (fresh : Disjoint {h,k,j,i,x,y,z} (verts R)) :
    InQ (pencil h k j i x y z ∪ arms R x y z u v a b c d) := by
  obtain ⟨hx,hy,hz,hf⟩ := Join.stage leaves nd fresh
  have ho := Join.supported leaves
  have big : 3 < (verts R).card := by
    have hc : ({u,v,a,b,c,d} : Pts).card = 6 := by
      simpa using List.toFinset_card_of_nodup old
    have hle := Finset.card_le_card ho
    omega
  have dx : x ∉ ({u,v,a,b,c,d} : Pts) :=
    Finset.disjoint_left.mp (fresh.mono_right ho) (by simp)
  have dy : y ∉ ({u,v,a,b,c,d} : Pts) :=
    Finset.disjoint_left.mp (fresh.mono_right ho) (by simp)
  have dz : z ∉ ({u,v,a,b,c,d} : Pts) :=
    Finset.disjoint_left.mp (fresh.mono_right ho) (by simp)
  simp [List.nodup_cons] at old
  simp at dx dy dz
  have hcd := leaves_separate hq gap big (leaves c (by simp)) (leaves d (by simp)) (by grind)
  have hab := leaves_separate hq gap big (leaves a (by simp)) (leaves b (by simp)) (by grind)
  have huv := leaves_separate hq gap big (leaves u (by simp)) (leaves v (by simp)) (by grind)
  have hzQ : InQ (insert {z,c,d} R) := leafQ hq hz (by grind) (by grind) (by grind) hcd
  have hyQ : InQ (insert {y,a,b} (insert {z,c,d} R)) := by
    apply leafQ hzQ hy (by grind) (by grind) (by grind)
    intro e he hea
    rcases Finset.mem_insert.mp he with rfl|he
    · simp at hea; grind
    exact hab e he hea
  have hxQ : InQ (arms R x y z u v a b c d) := by
    apply leafQ hyQ hx (by grind) (by grind) (by grind)
    intro e he heu
    rcases Finset.mem_insert.mp he with rfl|he
    · simp at heu; grind
    rcases Finset.mem_insert.mp he with rfl|he
    · simp at heu; grind
    exact huv e he heu
  apply pencilQ hxQ nd hf
  intro he
  rcases Finset.mem_insert.mp he with he|he
  · have hy' : y ∈ ({x,u,v} : Pts) := he ▸ (show y ∈ ({x,y,z} : Pts) by simp)
    simp [List.nodup_cons] at nd
    simp at hy'
    grind
  exact hx (subset_verts he (Finset.mem_insert_self ..))

end Descent
