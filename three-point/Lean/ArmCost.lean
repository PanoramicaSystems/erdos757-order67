import Base
import Origins

/-!
The lower bound in the forward construction. Restrict a transversal to
the original support. The number of points still required on the pencil
depends on how many of the three pairs the restriction can hit.
-/

namespace Descent
open Liu757 OpenProblemsLab.HY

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

open ArmCost in
/-- A minimum on the original family pays for none of the three pairs,
and one extra payment cannot reach all three. Thus the seven-point
attachment raises the cover number by at least four. -/
theorem join_cost {R : Fam} {h k j i x y z u v a b c d : ℕ}
    (nd : [h,k,j,i,x,y,z].Nodup)
    (fresh : Disjoint {h,k,j,i,x,y,z} (verts R))
    (avoid : ∀ T : Pts, Minimum R T → Disjoint T {u,v,a,b,c,d})
    (obstruction : ∀ T : Pts, IsTransversal R T → T.card = τ R + 1 →
      (u ∈ T ∨ v ∈ T) → (a ∈ T ∨ b ∈ T) → (c ∈ T ∨ d ∈ T) → False)
    (leaves : ∀ l ∈ ({u,v,a,b,c,d} : Pts), deg R l = 1)
    (hq : InQ (pencil h k j i x y z ∪ arms R x y z u v a b c d)) :
    τ R + 4 ≤ τ (pencil h k j i x y z ∪ arms R x y z u v a b c d) := by
  obtain ⟨T,ht,hcost⟩ := hq.clean.opt
  have ho : ({u,v,a,b,c,d} : Pts) ⊆ verts R := by
    intro l hl
    have hpos : 0 < deg R l := by rw [leaves l hl]; decide
    obtain ⟨e,he⟩ := Finset.card_pos.mp hpos
    exact mem_verts.mpr ⟨e,Finset.mem_filter.mp he⟩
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

end Descent
