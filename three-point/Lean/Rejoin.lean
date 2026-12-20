import Pattern
import ArmCost
import Join
/- Adapted from Origins, Join and ArmCost of the private descent.
Here the old points need only be supported and the pairs nonadjacent. -/
namespace Descent.Forward.Rejoin
open Liu757 OpenProblemsLab.HY
variable {R : Fam} {x y z u v a b c d : ℕ}

private lemma arm_support (hu : u ∈ verts R) (hv : v ∈ verts R) (x : ℕ) :
    verts (insert {x,u,v} R) = insert x (verts R) := by
  ext i
  rw [Finset.mem_insert]
  constructor
  · intro hi
    obtain ⟨e,he,hie⟩ := mem_verts.mp hi
    rcases Finset.mem_insert.mp he with rfl|he
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hie
      rcases hie with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr hu
      · exact Or.inr hv
    · exact Or.inr (subset_verts he hie)
  · rintro (rfl|hi)
    · exact mem_verts.mpr ⟨_,Finset.mem_insert_self ..,Finset.mem_insert_self ..⟩
    · exact verts_mono (Finset.subset_insert ..) hi

theorem arms_verts
    (leaves : ({u,v,a,b,c,d} : Pts) ⊆ verts R) :
    verts (arms R x y z u v a b c d) = insert x (insert y (insert z (verts R))) := by
  have h := leaves
  have h1 := h.trans (Finset.subset_insert ({z,c,d} : Pts) R |> verts_mono)
  have h2 := h1.trans (Finset.subset_insert ({y,a,b} : Pts) _ |> verts_mono)
  unfold arms
  rw [arm_support (h2 (show u ∈ _ by simp)) (h2 (show v ∈ _ by simp)),
      arm_support (h1 (show a ∈ _ by simp)) (h1 (show b ∈ _ by simp)),
      arm_support (h (show c ∈ _ by simp)) (h (show d ∈ _ by simp))]

namespace Join

private theorem clear {w : ℕ} (hw : w ∉ verts R) (hx : w ≠ x)
    (hu : w ≠ u) (hv : w ≠ v) : w ∉ verts (insert {x,u,v} R) := by
  intro hm
  obtain ⟨e,he,hwe⟩ := mem_verts.mp hm
  rcases Finset.mem_insert.mp he with rfl|he
  · simp [hx,hu,hv] at hwe
  exact hw (subset_verts he hwe)

/-- Freshness at each attachment, in reverse insertion order. -/
theorem stage (leaves : ({u,v,a,b,c,d} : Pts) ⊆ verts R)
    (nd : [h,k,j,i,x,y,z].Nodup) (fresh : Disjoint {h,k,j,i,x,y,z} (verts R)) :
    x ∉ verts (insert {y,a,b} (insert {z,c,d} R)) ∧
    y ∉ verts (insert {z,c,d} R) ∧ z ∉ verts R ∧
    Disjoint {h,k,j,i} (verts (arms R x y z u v a b c d)) := by
  have hx : x ∉ verts R := Finset.disjoint_left.mp fresh (by simp)
  have hy : y ∉ verts R := Finset.disjoint_left.mp fresh (by simp)
  have hz : z ∉ verts R := Finset.disjoint_left.mp fresh (by simp)
  have fx : x ∉ ({u,v,a,b,c,d} : Pts) := fun hm => hx (leaves hm)
  have fy : y ∉ ({u,v,a,b,c,d} : Pts) := fun hm => hy (leaves hm)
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
theorem join_counts (leaves : ({u,v,a,b,c,d} : Pts) ⊆ verts R)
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
theorem joinQ (hq : InQ R) (huv : Apart R u v) (hab : Apart R a b) (hcd : Apart R c d)
    (leaves : ({u,v,a,b,c,d} : Pts) ⊆ verts R)
    (old : [u,v,a,b,c,d].Nodup) (nd : [h,k,j,i,x,y,z].Nodup)
    (fresh : Disjoint {h,k,j,i,x,y,z} (verts R)) :
    InQ (pencil h k j i x y z ∪ arms R x y z u v a b c d) := by
  obtain ⟨hx,hy,hz,hf⟩ := Join.stage leaves nd fresh
  have ho := leaves
  have dx : x ∉ ({u,v,a,b,c,d} : Pts) :=
    Finset.disjoint_left.mp (fresh.mono_right ho) (by simp)
  have dy : y ∉ ({u,v,a,b,c,d} : Pts) :=
    Finset.disjoint_left.mp (fresh.mono_right ho) (by simp)
  have dz : z ∉ ({u,v,a,b,c,d} : Pts) :=
    Finset.disjoint_left.mp (fresh.mono_right ho) (by simp)
  simp [List.nodup_cons] at old
  simp at dx dy dz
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

namespace ArmCost

/-- Every transversal of the pencil pays for the rim and some other
point. A prescribed tip forces at least three payments, and prescribing
all three tips forces a fourth. -/
private lemma pencil_pay {h k j i x y z : ℕ} {T : Pts}
    (nd : [h,k,j,i,x,y,z].Nodup) (ht : IsTransversal (pencil h k j i x y z) T) :
    2 ≤ T.card ∧ ((x ∈ T ∨ y ∈ T ∨ z ∈ T) → 3 ≤ T.card) ∧
      (x ∈ T → y ∈ T → z ∈ T → 4 ≤ T.card) := by
  obtain ⟨r,hr⟩ := ht {k,j,i} (by simp [pencil])
  obtain ⟨hrim,hrT⟩ := Finset.mem_inter.mp hr
  simp [List.nodup_cons] at nd
  simp [IsTransversal, pencil, Finset.Nonempty] at ht
  simp at hrim
  refine ⟨?_,?_,?_⟩
  · by_contra hc
    have he : ∀ a ∈ T, a = r :=
      fun a ha => Finset.card_le_one_iff.mp (show T.card ≤ 1 by omega) ha hrT
    grind
  · intro htip
    have ⟨t,htT,htip'⟩ : ∃ t ∈ T, t = x ∨ t = y ∨ t = z := by
      rcases htip with hx|hy|hz
      · exact ⟨x,hx,by simp⟩
      · exact ⟨y,hy,by simp⟩
      · exact ⟨z,hz,by simp⟩
    have htr : t ≠ r := by grind
    have ⟨w,hw,hwr,hwt⟩ : ∃ w ∈ T, w ≠ r ∧ w ≠ t := by
      by_contra hn
      push Not at hn
      grind
    have hsub : ({w,t,r} : Pts) ⊆ T := by simp [Finset.insert_subset_iff,hw,htT,hrT]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hwt,hwr]),Finset.card_pair htr] at hc
    exact hc
  · intro hx hy hz
    have hsub : ({r,x,y,z} : Pts) ⊆ T := by simp [Finset.insert_subset_iff,hrT,hx,hy,hz]
    have hc := Finset.card_le_card hsub
    have hrn : r ∉ ({x,y,z} : Pts) := by simp; grind
    have hxn : x ∉ ({y,z} : Pts) := by simp; grind
    have hyz : y ≠ z := by grind
    rw [Finset.card_insert_of_notMem hrn,Finset.card_insert_of_notMem hxn,
      Finset.card_pair hyz] at hc
    exact hc

end ArmCost

open _root_.Descent.Forward.Rejoin.ArmCost in
/-- A minimum on the original family pays for none of the three pairs,
and one extra payment cannot reach all three. Thus the seven-point
attachment raises the cover number by at least four. -/
theorem join_cost {R : Fam} {h k j i x y z u v a b c d : ℕ}
    (nd : [h,k,j,i,x,y,z].Nodup)
    (fresh : Disjoint {h,k,j,i,x,y,z} (verts R))
    (avoid : ∀ T : Pts, Minimum R T → Disjoint T {u,v,a,b,c,d})
    (obstruction : ∀ T : Pts, IsTransversal R T → T.card = τ R + 1 →
      (u ∈ T ∨ v ∈ T) → (a ∈ T ∨ b ∈ T) → (c ∈ T ∨ d ∈ T) → False)
    (leaves : ({u,v,a,b,c,d} : Pts) ⊆ verts R)
    (hq : InQ (pencil h k j i x y z ∪ arms R x y z u v a b c d)) :
    τ R + 4 ≤ τ (pencil h k j i x y z ∪ arms R x y z u v a b c d) := by
  obtain ⟨T,ht,hcost⟩ := hq.clean.opt
  have ho := leaves
  have har := ht.mono Finset.subset_union_right
  have hr : R ⊆ arms R x y z u v a b c d :=
    ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)).trans (Finset.subset_insert _ _)
  have hold := (har.mono hr).inter_verts
  have hbase := tau_le hold
  have hsum := Finset.card_sdiff_add_card_inter T (verts R)
  have hp : IsTransversal (pencil h k j i x y z) (T \ verts R) := by
    intro e he
    obtain ⟨w,hw⟩ := ht e (Finset.mem_union_left _ he)
    obtain ⟨hwe,hwt⟩ := Finset.mem_inter.mp hw
    have hnew : w ∈ ({h,k,j,i,x,y,z} : Pts) := by
      simp [pencil] at he
      rcases he with rfl|rfl|rfl|rfl <;> simp at hwe ⊢ <;> grind
    exact ⟨w,Finset.mem_inter.mpr ⟨hwe,
      Finset.mem_sdiff.mpr ⟨hwt,Finset.disjoint_left.mp fresh hnew⟩⟩⟩
  obtain ⟨h2,h3,h4⟩ := pencil_pay nd hp
  have arm : ∀ l p q : ℕ, l ∈ ({h,k,j,i,x,y,z} : Pts) → p ∈ ({u,v,a,b,c,d} : Pts) →
      q ∈ ({u,v,a,b,c,d} : Pts) → ({l,p,q} : Pts) ∈ arms R x y z u v a b c d →
      l ∈ T \ verts R ∨ (p ∈ T ∩ verts R ∨ q ∈ T ∩ verts R) := by
    intro l p q hl hh hh' he
    obtain ⟨w,hw⟩ := har _ he
    obtain ⟨hwe,hwt⟩ := Finset.mem_inter.mp hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hwe
    rcases hwe with rfl|rfl|rfl
    · exact .inl (Finset.mem_sdiff.mpr ⟨hwt,Finset.disjoint_left.mp fresh hl⟩)
    · exact .inr (.inl (Finset.mem_inter.mpr ⟨hwt,ho hh⟩))
    · exact .inr (.inr (Finset.mem_inter.mpr ⟨hwt,ho hh'⟩))
  have hx := arm x u v (by simp) (by simp) (by simp) (by simp [arms])
  have hy := arm y a b (by simp) (by simp) (by simp) (by simp [arms])
  have hz := arm z c d (by simp) (by simp) (by simp) (by simp [arms])
  by_cases hmin : (T ∩ verts R).card = τ R
  · have hdis := Finset.disjoint_left.mp (avoid _ ⟨hold,hmin⟩)
    have hx' := hx.resolve_right (fun h => h.elim (fun h => hdis h (by simp))
      (fun h => hdis h (by simp)))
    have hy' := hy.resolve_right (fun h => h.elim (fun h => hdis h (by simp))
      (fun h => hdis h (by simp)))
    have hz' := hz.resolve_right (fun h => h.elim (fun h => hdis h (by simp))
      (fun h => hdis h (by simp)))
    have := h4 hx' hy' hz'
    omega
  by_cases hone : (T ∩ verts R).card = τ R + 1
  · have htip : x ∈ T \ verts R ∨ y ∈ T \ verts R ∨ z ∈ T \ verts R := by
      rcases hx with hx|hx
      · exact .inl hx
      rcases hy with hy|hy
      · exact .inr (.inl hy)
      rcases hz with hz|hz
      · exact .inr (.inr hz)
      exact False.elim (obstruction _ hold hone hx hy hz)
    have := h3 htip
    omega
  omega

end Descent.Forward.Rejoin
