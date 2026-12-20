import Capacity

/-!
## Gluing a layer at a coprime difference

The scaled old coordinates are multiples of 269. Internal coordinates
have distinct nonzero residues and no pair sums to zero modulo 269.
In the remaining case with three internal coordinates, a fourth old
coordinate in a pair-sum equality is an input of the layer.
-/
namespace Progression757.Chain
open Review757
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {X Y S T V : Finset ℕ} {x y z a b c d h k n : ℕ}

variable {i j k l r t : ℕ}

def aff (b d i : ℕ) := b+d*i
abbrev scale := aff 0 269
abbrev pic (a d : ℕ) := aff (269*a) d

def old (X : Finset ℕ) := X.image scale
def fresh (a d : ℕ) := I.image (pic a d)
def block (a d : ℕ) := O.image (pic a d)
def step (X : Finset ℕ) (a d : ℕ) := old X ∪ fresh a d

lemma aff.inj (b : ℕ) (p : 0 < d) : Function.Injective (aff b d) :=
  fun _ _ eq => Nat.mul_left_cancel p (Nat.add_left_cancel eq)

lemma aff.lt (b : ℕ) (p : 0 < d) : aff b d i < aff b d j ↔ i < j := by
  simp only [aff, Nat.add_lt_add_iff_left, Nat.mul_lt_mul_left p]

lemma aff.sum (b : ℕ) (p : 0 < d) :
    aff b d i + aff b d j = aff b d k + aff b d l ↔ i+j = k+l := by
  have pair (x y : ℕ) : aff b d x + aff b d y = (b+b) + d*(x+y) := by
    unfold aff
    ring
  rw [pair,pair,Nat.add_left_cancel_iff]
  exact ⟨Nat.mul_left_cancel p,congrArg _⟩

lemma aff.ap (b : ℕ) (p : 0 < d) :
    aff b d i + aff b d k = 2*aff b d j ↔ i+k = 2*j := by
  rw [two_mul,two_mul,aff.sum b p]

lemma scaled (x : ℕ) : scale x = 269*x := by simp [scale,aff]
lemma inputLeft : pic a d 0 = scale a := by simp [pic,scale,aff]
lemma inputRight : pic a d 269 = scale (a+d) := by
  unfold pic scale aff
  ring

theorem data :
    I.card = 9 ∧ O = I ∪ {0,269} ∧ 101 ∈ I ∧ 119 ∈ I ∧
    (∀ i ∈ I, 0 < i ∧ i ≤ 159) ∧
    (∀ i ∈ I, ∀ j ∈ I, (i+j)%269 ≠ 0) ∧
    (∀ i ∈ O, ∀ j ∈ O, ∀ k ∈ O, i < j → j < k → i+k = 2*j →
      ¬(i = 0 ∧ k = 269)) := by decide +kernel

lemma ranges (hi : i ∈ I) : 0 < i ∧ i < 269 := by
  have := data.2.2.2.2.1 i hi
  omega

lemma oldMod (hx : x ∈ old X) : x ≡ 0 [MOD 269] := by
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
  rw [scaled]
  exact Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)

lemma picMod : pic a d i ≡ d*i [MOD 269] := by
  unfold pic aff
  rw [Nat.add_comm]
  exact Nat.add_mul_mod_self_left _ _ _

lemma noInterior (u : Nat.Coprime 269 d) (hi : i ∈ I)
    (e : d*i ≡ 0 [MOD 269]) : False := by
  have m := u.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp e)
  have q := Nat.mod_eq_zero_of_dvd m
  rw [Nat.mod_eq_of_lt (ranges hi).2] at q
  exact (ranges hi).1.ne' q

lemma separate (u : Nat.Coprime 269 d) : Disjoint (old X) (fresh a d) := by
  apply Finset.disjoint_left.mpr
  intro i hi m
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp m
  exact noInterior u hj (picMod.symm.trans (oldMod hi))

lemma threeNew (u : Nat.Coprime 269 d)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hx : x ∈ old X)
    (e : pic a d i + pic a d j = pic a d k + x) : x ∈ block a d := by
  have eq : d*(i+j) ≡ d*k [MOD 269] := by
    have f : pic a d i + pic a d j ≡ d*i+d*j [MOD 269] := picMod.add picMod
    rw [e,← Nat.mul_add] at f
    have g : pic a d k + x ≡ d*k+0 [MOD 269] := picMod.add (oldMod hx)
    exact f.symm.trans g
  have m := Nat.ModEq.cancel_left_of_coprime u eq
  have := ranges hi
  have := ranges hj
  have := ranges hk
  have h : i+j = k ∨ i+j = k+269 := by unfold Nat.ModEq at m; omega
  suffices ∃ t ∈ ({0,269} : Finset ℕ), i+j = k+t by
    obtain ⟨t,ht,p⟩ := this
    refine Finset.mem_image.mpr ⟨t,by rw [data.2.1]; exact Finset.mem_union_right _ ht,?_⟩
    have l : pic a d i + pic a d j = pic a d k + pic a d t := by
      unfold pic aff
      rw [show 269*a+d*i + (269*a+d*j) = 2*(269*a) + d*(i+j) by ring,p]
      ring
    exact Nat.add_left_cancel (l.symm.trans e)
  exact h.elim (fun h => ⟨0,by simp,h⟩) (fun h => ⟨269,by simp,h⟩)

end Progression757.Chain
