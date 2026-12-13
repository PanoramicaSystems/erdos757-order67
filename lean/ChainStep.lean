module

public import ChainGood

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
For every choice with no progression, use one unit of the size bound
only when at least one of the two output points is selected.
-/

@[expose] public section

open Erdos757EightFifteenths
namespace PA757.Chain

open FiniteCheck

variable {x d n b : ℕ} {l : List ℕ} {f : ℕ → Bool}

theorem Safe.compose (h : Safe f) (a : ℕ) (hd : 0 < d) : Safe (f ∘ affine a d) := by
  intro i j k he ne
  exact h _ _ _ ((affine_sum hd).mpr he) ((affine_injective a hd).ne ne)

theorem Safe.block (h : Safe f) :
    occupancy f core + (f 0 || f 269).toNat ≤ 5 + (f 101 || f 119).toNat := by
  have hi := next_block (f 0) (f 49) (f 75) (f 83) (f 98) (f 101)
    (f 117) (f 119) (f 121) (f 159) (f 269)
    (h _ _ _ (by decide) (by decide)) (h _ _ _ (by decide) (by decide))
    (h _ _ _ (by decide) (by decide)) (h _ _ _ (by decide) (by decide))
    (h _ _ _ (by decide) (by decide)) (h _ _ _ (by decide) (by decide))
    (h _ _ _ (by decide) (by decide)) (h _ _ _ (by decide) (by decide))
    (h _ _ _ (by decide) (by decide))
  simpa only [occupancy,core,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,Nat.add_assoc] using hi

theorem Seed.next_bound (h : Seed l x d n b) (hf : Safe f) :
    occupancy f (extend l x d) ≤
      b + 5 + (f (affine (269*x) d 101) || f (affine (269*x) d 119)).toNat := by
  let g := affine (269*x) d
  let m := fun t : ℕ => 269*t
  have hm : affine 0 269 = m := by funext t; simp [affine,m]
  have hs := hf.compose 0 (show 0 < 269 by decide)
  rw [hm] at hs
  have ho := h.bound (f ∘ m) hs
  have hb := (hf.compose (269*x) h.pos).block
  have hx : m x = affine (269*x) d 0 := by simp [m,affine]
  have hy : m (x+d) = affine (269*x) d 269 := by unfold m affine; ring
  have he : occupancy f (extend l x d) = occupancy (f ∘ m) l + occupancy (f ∘ g) core := by
    simp only [occupancy,extend,List.map_append,List.sum_append,List.map_map,
      m,g,Function.comp_def]
  simp only [Function.comp_apply,hx,hy] at ho hb
  rw [he]
  unfold g
  omega

theorem Seed.next (h : Seed l x d n b) :
    Seed (extend l x d) (affine (269*x) d 101) (d*18) (n+9) (b+5) := by
  have hy : affine (269*x) d 101 + d*18 = affine (269*x) d 119 := by
    unfold affine
    omega
  constructor
  · apply List.nodup_append.mpr
    refine ⟨h.distinct.map (fun _ _ he => Nat.mul_left_cancel (by decide : 0 < 269) he),
      core_distinct.map (affine_injective _ h.pos),?_⟩
    intro u hu v hv
    exact old_added h.unit hu hv
  · exact extend_good h.good h.pos h.unit x
  · simp [extend,h.size,core]
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨101,by decide,rfl⟩))
  · rw [hy]
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨119,by decide,rfl⟩))
  · exact Nat.mul_pos h.pos (by decide)
  · exact h.unit.mul_right (by decide)
  intro f hf
  rw [hy]
  exact h.next_bound hf

theorem Seed.iterate (h : Seed l x d n b) (k : ℕ) :
    ∃ l' x' d', Seed l' x' d' (n+9*k) (b+5*k) := by
  induction k with
  | zero => exact ⟨_,_,_,h⟩
  | succ k ih =>
    obtain ⟨l',x',d',h'⟩ := ih
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
    exact ⟨_,_,_,h'.next⟩

theorem Seed.upper (h : Seed l x d n b) : Upper n (b+1) := by
  refine ⟨points l,h.good.is45,(card_points h.distinct).trans h.size,?_⟩
  intro S hs hS
  rw [selected_card hs h.distinct]
  have hf : Safe (selected S) := selected_ap hS
  have hb := h.bound _ hf
  have ht : (selected S x || selected S (x+d)).toNat ≤ 1 := by
    cases (selected S x || selected S (x+d)) <;> decide
  exact hb.trans (Nat.add_le_add_left ht b)

theorem Seed.chain (h : Seed l x d n b) (k : ℕ) : Upper (n+9*k) (b+1+5*k) := by
  obtain ⟨_,_,_,h'⟩ := h.iterate k
  rw [show b + 1 + 5*k = b + 5*k + 1 by omega]
  exact h'.upper

end PA757.Chain

