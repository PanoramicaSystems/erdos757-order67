import Preserve
import Distances

/-!
## Exact guarantee on real sets with a cut of size at most three

The construction is on natural numbers. Both the admissibility test
and the Sidon condition refer to the resulting sets of real numbers.
-/

namespace Progression757
open Descent
namespace Chain

set_option maxHeartbeats 2400000
variable {X Y S T V : Finset ℕ} {x y z a d n : ℕ}

lemma free_real (h : IsSidon (T.map toR : Set ℝ)) : Free T := by
  intro i hi j hj k hk ij _ e
  have m : ∀ u ∈ T, (u : ℝ) ∈ T.map toR := fun u hu => Finset.mem_map.mpr ⟨u,hu,rfl⟩
  rw [two_mul] at e
  have r := h _ (m i hi) _ (m j hj) _ (m k hk) _ (m j hj) (by exact_mod_cast e)
  exact ij.ne (Nat.cast_injective (r.elim And.left And.left))

lemma State.upper (s : State X a d n) {B : Finset ℝ}
    (sub : B ⊆ X.map toR) (h : IsSidon (B : Set ℝ)) : B.card ≤ U n := by
  obtain ⟨T,rfl⟩ := Transfer.recover toR (S := B) (by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (sub hr)
    exact ⟨i,rfl⟩)
  rw [Finset.card_map]
  exact (s.cap T (Finset.map_subset_map.mp sub) (free_real h)).1

def rest (X : Finset ℕ) (a d : ℕ) := old X \ {scale a,scale (a+d)}

lemma State.deleted (s : State X a d n) :
    step X a d \ (rest X a d ∪ fresh a d) = {scale a,scale (a+d)} := by
  have first : scale a ∈ old X := Finset.mem_image.mpr ⟨a,s.start,rfl⟩
  have last : scale (a+d) ∈ old X := Finset.mem_image.mpr ⟨_,s.finish,rfl⟩
  ext x
  constructor
  · intro h
    obtain ⟨m,l⟩ := Finset.mem_sdiff.mp h
    rcases Finset.mem_union.mp m with t|t
    · by_contra k
      exact l (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨t,k⟩))
    exact (l (Finset.mem_union_right _ t)).elim
  intro h
  have ox : x ∈ old X := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ox,?_⟩
  intro bad
  rcases Finset.mem_union.mp bad with v|v
  · exact (Finset.mem_sdiff.mp v).2 h
  exact Finset.disjoint_left.mp (separate s.unit) ox v

lemma State.outside (s : State X a d n) : Disjoint (block a d) (rest X a d) := by
  apply Finset.disjoint_left.mpr
  intro x hx mx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨o,w⟩ := Finset.mem_sdiff.mp mx
  rcases endpoint s.unit hi o with rfl|rfl
  · exact w (by simp [inputLeft])
  exact w (by simp [inputRight])

lemma State.graph (s : State X a d n) (lo : 3 ≤ n) :
    Transfer.Cut (apEdges ((step X a d).map toR)) ((step X a d).map toR)
      ((rest X a d).map toR) ((fresh a d).map toR) ∧
    (((step X a d).map toR) \ ((rest X a d).map toR ∪ (fresh a d).map toR)).card = 2 := by
  have sz : (((step X a d).map toR) \ ((rest X a d).map toR ∪ (fresh a d).map toR)).card = 2 := by
    have ne : scale a ≠ scale (a+d) := fun e =>
      (show a ≠ a+d by have := s.pos; omega) (aff.inj _ (by decide : 0 < 269) e)
    rw [← Finset.map_union,← Finset.map_sdiff,Finset.card_map,s.deleted]
    simp [ne]
  have inc : rest X a d ⊆ old X := Finset.sdiff_subset
  have dis : Disjoint (old X) (fresh a d) := separate s.unit
  refine ⟨⟨Finset.map_subset_map.mpr (inc.trans Finset.subset_union_left),
    Finset.map_subset_map.mpr Finset.subset_union_right,Finset.map_nonempty.mpr ?_,
    Finset.map_nonempty.mpr ?_,(Finset.disjoint_map _).mpr (dis.mono_left inc),?_,by omega⟩,sz⟩
  · apply Finset.card_pos.mp
    have t := Finset.card_le_card (show old X ⊆ rest X a d ∪ {scale a,scale (a+d)} from by
      intro i hi
      by_cases m : i ∈ ({scale a,scale (a+d)} : Finset ℕ)
      · exact Finset.mem_union_right _ m
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,m⟩))
    have m := t.trans (Finset.card_union_le _ _)
    have b := Finset.card_insert_le (scale a) ({scale (a+d)} : Finset ℕ)
    rw [Finset.card_singleton] at b
    rw [sizeOld,s.size] at m
    omega
  · exact Finset.card_pos.mp (by rw [sizeFresh _ s.pos]; decide)
  intro e he
  obtain ⟨x,y,z,hx,hy,hz,xy,_,p,rfl⟩ := mem_apEdges.mp he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hz
  change (i : ℝ) + (k : ℝ) = 2 * (j : ℝ) at p
  have sub (W : Finset ℕ) (m : i ∈ W ∧ j ∈ W ∧ k ∈ W) :
      ({toR i,toR j,toR k} : Finset ℝ) ⊆ W.map toR := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact Finset.mem_map.mpr ⟨_,m.1,rfl⟩
    · exact Finset.mem_map.mpr ⟨_,m.2.1,rfl⟩
    exact Finset.mem_map.mpr ⟨_,m.2.2,rfl⟩
  rcases localAP s.unit hi hj hk (Nat.cast_lt.mp xy) (by exact_mod_cast p) with m|m
  · exact Or.inr (((Finset.disjoint_map _).mpr dis).mono_left (sub _ m))
  exact Or.inl (((Finset.disjoint_map _).mpr s.outside).mono_left (sub _ m))

end Chain

/-- An attaining set of natural coordinates with a displayed two-point cut. -/
theorem sharp_examples (n : ℕ) (big : 14 < n) :
    ∃ (W : Finset ℕ) (X Y : Finset ℝ), W.card = n ∧ Is45 (W.map toR : Set ℝ) ∧
      Transfer.Cut (apEdges (W.map toR)) (W.map toR) X Y ∧
      (W.map toR \ (X ∪ Y)).card = 2 ∧
      (∀ T ⊆ W.map toR, IsSidon (T : Set ℝ) → T.card ≤ (5*n+11)/9) := by
  obtain ⟨V,a,d,s⟩ := Chain.states (n := n-9) (by omega)
  obtain ⟨cut,size⟩ := s.graph (by omega)
  have ext := s.extend
  rw [Nat.sub_add_cancel (by omega : 9 ≤ n)] at ext
  exact ⟨_,_,_,ext.size,ext.geom.admissible,cut,size,fun _ sub h => ext.upper sub h⟩

/-- The minimum, over the restricted class, of the largest Sidon size.
The ceiling of (5n+3)/9 is written using natural floor division. -/
theorem exact_restricted (n : ℕ) (big : 14 < n) :
    IsLeast {m : ℕ | ∃ F X Y : Finset ℝ, F.card = n ∧ Is45 (F : Set ℝ) ∧
      Transfer.Cut (apEdges F) F X Y ∧
      (∃ S ⊆ F, IsSidon (S : Set ℝ) ∧ S.card = m) ∧
      (∀ T ⊆ F, IsSidon (T : Set ℝ) → T.card ≤ m)} ((5*n+11)/9) := by
  constructor
  · obtain ⟨W,X,Y,sz,h,cut,_,bound⟩ := sharp_examples n big
    have card : (W.map toR).card = n := by rw [Finset.card_map,sz]
    obtain ⟨S,sub,s,k⟩ := cut_sidon h (by omega) cut
    rw [card] at k
    exact ⟨_,_,_,card,h,cut,⟨_,sub,s,le_antisymm (bound S sub s) k⟩,bound⟩
  rintro m ⟨F,X,Y,card,h,cut,_,upper⟩
  obtain ⟨S,sub,s,k⟩ := cut_sidon h (by omega) cut
  rw [card] at k
  exact k.trans (upper S sub s)

end Progression757
#print axioms Progression757.sharp_examples
#print axioms Progression757.exact_restricted
