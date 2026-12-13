module

public import SidonBlocks

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
The anonymous reader's eleven-point block and its output pair, as quoted
at https://www.erdosproblemaday.com/day/757-reader-five-ninths-refereed.
The extension here starts from any integer list with a suitable pair.
-/

@[expose] public section

open Erdos757EightFifteenths
namespace PA757.Chain

open FiniteCheck

def core : List ℕ := [49,75,83,98,101,117,119,121,159]
def block : List ℕ := 0 :: 269 :: core

def affine (a d t : ℕ) : ℕ := a + d * t

def extend (l : List ℕ) (x d : ℕ) : List ℕ :=
  l.map (269 * ·) ++ core.map (affine (269 * x) d)

def Good (l : List ℕ) : Prop :=
  ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, ∀ d ∈ l, a < b → b < c → c < d →
    a + d ≠ b + c ∧ (a + c = b + b → a + d ≠ c + c) ∧
      (b + d = c + c → a + d ≠ b + b)

instance (l : List ℕ) : Decidable (Good l) := by unfold Good; infer_instance

def Safe (f : ℕ → Bool) : Prop :=
  ∀ a b c, a + c = b + b → a ≠ b → allowed3 (f a) (f b) (f c)

def occupancy (f : ℕ → Bool) (l : List ℕ) : ℕ := (l.map fun a => (f a).toNat).sum

/-- Every allowed choice at the largest possible size must meet the pair.
The bound may have slack for a particular choice or even for all choices. -/
structure Seed (l : List ℕ) (x d n b : ℕ) : Prop where
  distinct : l.Nodup
  good : Good l
  size : l.length = n
  left : x ∈ l
  right : x + d ∈ l
  pos : 0 < d
  unit : Nat.Coprime 269 d
  bound : ∀ f, Safe f → occupancy f l ≤ b + (f x || f (x + d)).toNat

def Upper (n m : ℕ) : Prop :=
  ∃ F : Finset ℝ, Is45 (F : Set ℝ) ∧ F.card = n ∧
    ∀ S ⊆ (F : Set ℝ), IsSidon S → S.ncard ≤ m

def Exact (n m : ℕ) : Prop :=
  (∀ F : Finset ℝ, Is45 (F : Set ℝ) → F.card = n →
      ∃ S ⊆ (F : Set ℝ), IsSidon S ∧ m ≤ S.ncard) ∧ Upper n m

variable {l : List ℕ} {x d n b : ℕ} {a t u v w : ℕ}

theorem affine_lt (hd : 0 < d) : affine a d t < affine a d u ↔ t < u := by
  rw [affine,affine,Nat.add_lt_add_iff_left,Nat.mul_lt_mul_left hd]

theorem affine_injective (a : ℕ) (hd : 0 < d) : Function.Injective (affine a d) :=
  fun _ _ h => Nat.mul_left_cancel hd (Nat.add_left_cancel h)

theorem affine_sum (hd : 0 < d) : affine a d t + affine a d u = affine a d v + affine a d w ↔
    t + u = v + w := by
  have he : ∀ i j, affine a d i + affine a d j = a + a + d * (i + j) := by
    intro i j
    simp only [affine,Nat.mul_add]
    omega
  rw [he,he,Nat.add_right_inj]
  exact ⟨Nat.mul_left_cancel hd,congrArg _⟩

theorem Good.map (h : Good l) (a : ℕ) (hd : 0 < d) : Good (l.map (affine a d)) := by
  intro p hp q hq r hr s hs hpq hqr hrs
  obtain ⟨p₀,hp₀,rfl⟩ := List.mem_map.mp hp
  obtain ⟨q₀,hq₀,rfl⟩ := List.mem_map.mp hq
  obtain ⟨r₀,hr₀,rfl⟩ := List.mem_map.mp hr
  obtain ⟨s₀,hs₀,rfl⟩ := List.mem_map.mp hs
  rw [affine_lt hd] at hpq hqr hrs
  simp only [ne_eq,affine_sum hd]
  exact h _ hp₀ _ hq₀ _ hr₀ _ hs₀ hpq hqr hrs

theorem block_good : Good block := by decide +kernel
theorem core_distinct : core.Nodup := by decide +kernel
theorem core_range : ∀ t ∈ core, 0 < t ∧ t < 269 := by decide +kernel
theorem block_range : ∀ t ∈ block, t ≤ 269 := by decide +kernel
theorem core_no_complements : ∀ t ∈ core, ∀ u ∈ core, t + u ≠ 269 := by decide +kernel
theorem core_mem (ht : t ∈ core) : t ∈ block := by simp [block,ht]
theorem interior_mem (ht : t ∈ block) (hp : 0 < t) (hu : t < 269) : t ∈ core := by
  simp only [block,List.mem_cons] at ht
  exact (ht.resolve_left hp.ne').resolve_left hu.ne

end PA757.Chain

