import LayerGeometry

/-!
## Preservation of both capacity bounds

An old selection missing both inputs can take six interior points,
but has already lost one. A selection containing at least one input
can add at most five points. The output penalty is preserved as well.
-/
namespace Progression757.Chain
open Review757
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {X Y S T V : Finset ℕ} {x y z a b c d h k n : ℕ}


lemma Free.pull (f : Free T) (p : 0 < d)
    (into : ∀ i ∈ X, aff b d i ∈ T) : Free X := by
  intro i hi j hj k hk ij jk e
  exact f _ (into i hi) _ (into j hj) _ (into k hk)
    ((aff.lt _ p).mpr ij) ((aff.lt _ p).mpr jk) ((aff.ap _ p).mpr e)

lemma selection (sub : T ⊆ step X a d) (s : State X a d n) :
    ∃ L ⊆ X, ∃ R ⊆ I, T.card = L.card + R.card ∧
      (∀ i ∈ L, scale i ∈ T) ∧ (∀ i ∈ R, pic a d i ∈ T) := by
  let L := X.filter (fun i => scale i ∈ T)
  let R := I.filter (fun i => pic a d i ∈ T)
  have m : L ⊆ X := Finset.filter_subset _ _
  have q : R ⊆ I := Finset.filter_subset _ _
  have left : ∀ i ∈ L, scale i ∈ T := fun _ h => (Finset.mem_filter.mp h).2
  have right : ∀ i ∈ R, pic a d i ∈ T := fun _ h => (Finset.mem_filter.mp h).2
  have eq : T = old L ∪ R.image (pic a d) := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp (sub hx) with v|v
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp v
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩,rfl⟩)
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp v
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩,rfl⟩)
    intro hx
    rcases Finset.mem_union.mp hx with v|v
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp v
      exact left i hi
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp v
    exact right i hi
  refine ⟨L,m,R,q,?_,left,right⟩
  have dis : Disjoint (old L) (R.image (pic a d)) :=
    (separate (a := a) s.unit).mono_right (Finset.image_mono _ q)
  rw [eq,Finset.card_union_of_disjoint dis,old,
    Finset.card_image_of_injective _ (aff.inj _ (by decide : 0 < 269)),
    Finset.card_image_of_injective _ (aff.inj _ s.pos)]

lemma shiftAdd : pic a d 101 + d*18 = pic a d 119 := by
  unfold pic aff
  ring

theorem State.nextCap (s : State X a d n) :
    Cap (step X a d) (pic a d 101) (d*18) (U (n+9)) := by
  intro T sub f
  obtain ⟨L,m,R,q,card,left,right⟩ := selection sub s
  have lc := s.cap L m (f.pull (by decide : 0 < 269) left)
  have restrictR (i : ℕ) (hi : pic a d i ∈ T) : Free (R ∪ {i}) := by
    refine f.pull (b := 269*a) s.pos ?_
    intro j hj
    rcases Finset.mem_union.mp hj with h|h
    · exact right j h
    rwa [Finset.mem_singleton.mp h]
  have budget : L.card+R.card ≤ U n + 5 ∧
      (101 ∉ R → 119 ∉ R → L.card+R.card+1 ≤ U n+5) := by
    by_cases x : a ∈ L
    · have t := layerLeft q (restrictR 0 (by rw [inputLeft]; exact left _ x))
      exact ⟨by omega,fun r w => by have := t.2 r w; omega⟩
    by_cases y : a+d ∈ L
    · have t := layerRight q (restrictR 269 (by rw [inputRight]; exact left _ y))
      exact ⟨by omega,fun r w => by have := t.2 r w; omega⟩
    have := lc.2 x y
    have t := layerNone q (by simpa using f.pull s.pos right)
    exact ⟨by omega,fun r w => by have := t.2 r w; omega⟩
  rw [shiftAdd,card,show U (n+9) = U n + 5 by unfold U; omega]
  exact ⟨budget.1,fun i j =>
    budget.2 (fun r => i (right _ r)) (fun r => j (right _ r))⟩

lemma sizeOld (X : Finset ℕ) : (old X).card = X.card :=
  Finset.card_image_of_injective _ (aff.inj _ (by decide : 0 < 269))

lemma sizeFresh (a : ℕ) (p : 0 < d) : (fresh a d).card = 9 := by
  rw [fresh,Finset.card_image_of_injective _ (aff.inj _ p),data.1]

theorem State.extend (s : State X a d n) :
    State (step X a d) (pic a d 101) (d*18) (n+9) := by
  refine ⟨?_,?_,?_,Nat.mul_pos s.pos (by decide),s.unit.mul_right (by decide +kernel),
    s.nextGood,s.nextCap⟩
  · rw [step,Finset.card_union_of_disjoint (separate s.unit),sizeOld,s.size,sizeFresh _ s.pos]
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨101,data.2.2.1,rfl⟩)
  rw [shiftAdd]
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨119,data.2.2.2.1,rfl⟩)

theorem states (lo : 3 ≤ n) : ∃ X a d, State X a d n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hi : n ≤ 11
    · exact seeds lo hi
    obtain ⟨X,a,d,s⟩ := ih (n-9) (by omega) (by omega)
    have := s.extend
    rw [Nat.sub_add_cancel (by omega : 9 ≤ n)] at this
    exact ⟨_,_,_,this⟩

end Progression757.Chain
