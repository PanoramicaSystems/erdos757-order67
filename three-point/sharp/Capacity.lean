import HitTest

/-!
## A finite certificate for a bound on progression-free subsets

A certificate is a list of sets which must be hit by the complement.
Singletons can be used to forbid designated outputs. Selected inputs
are fixed in advance and therefore need not be in the variable ground.
-/

namespace Progression757.Chain
open Review757
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {X Y S T V : Finset ℕ} {x y z a b c d h k n : ℕ}

open OpenProblemsLab.HY

def Free (X : Finset ℕ) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a < b → b < c → a+c ≠ 2*b

def Cap (X : Finset ℕ) (a d h : ℕ) : Prop :=
  ∀ T ⊆ X, Free T → T.card ≤ h ∧ (a ∉ T → a+d ∉ T → T.card+1 ≤ h)

def Good (X : Finset ℕ) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X, a < b → b < c → c < d →
    a+d ≠ b+c ∧ (a+c = 2*b → a+d ≠ 2*c) ∧ (b+d = 2*c → a+d ≠ 2*b)

lemma Good.sub (g : Good X) (s : Y ⊆ X) : Good Y :=
  fun i hi j hj k hk l hl => g i (s hi) j (s hj) k (s hk) l (s hl)

def U (n : ℕ) := (5*n+11)/9

def O : Finset ℕ := {0,49,75,83,98,101,117,119,121,159,269}
def I : Finset ℕ := {49,75,83,98,101,117,119,121,159}

structure State (X : Finset ℕ) (a d n : ℕ) : Prop where
  size : X.card = n
  start : a ∈ X
  finish : a+d ∈ X
  pos : 0 < d
  unit : Nat.Coprime 269 d
  geom : Good X
  cap : Cap X a d (U n)

abbrev Certificate (X S V : Finset ℕ) (L : List (Finset ℕ)) (h : ℕ) : Prop :=
  h < X.card ∧ noCover (X.card-h-1) L = true ∧
  ∀ e ∈ L, e ⊆ X ∧ ((∃ i ∈ e, i ∈ V) ∨
    (∃ i ∈ e ∪ S, ∃ j ∈ e ∪ S, ∃ k ∈ e ∪ S, i < j ∧ j < k ∧ i+k = 2*j))

theorem certify {L : List (Finset ℕ)}
    (p : Certificate X S V L h) (sub : T ⊆ X) (f : Free (T ∪ S))
    (avoid : Disjoint T V) : T.card ≤ h := by
  have tr : IsTransversal L.toFinset (X \ T) := by
    intro e he
    obtain ⟨inc,why⟩ := p.2.2 e (List.mem_toFinset.mp he)
    by_contra fail
    have et : e ⊆ T := by
      intro i hi
      by_contra ni
      exact fail ⟨i,Finset.mem_inter.mpr ⟨hi,Finset.mem_sdiff.mpr ⟨inc hi,ni⟩⟩⟩
    have es : e ∪ S ⊆ T ∪ S := Finset.union_subset_union et (Finset.Subset.refl _)
    rcases why with ⟨i,hi,iv⟩|⟨i,hi,j,hj,k,hk,ij,jk,e⟩
    · exact Finset.disjoint_left.mp avoid (et hi) iv
    exact f i (es hi) j (es hj) k (es hk) ij jk e
  have := noCover_sound p.2.1 tr
  have := Finset.card_sdiff_add_card_eq_card sub
  have := p.1
  omega

lemma outputs {a b : ℕ} (m : a ∉ T) (n : b ∉ T) : Disjoint T {a,b} := by
  apply Finset.disjoint_left.mpr
  intro i hi h
  rcases Finset.mem_insert.mp h with rfl|h
  · exact m hi
  exact n ((Finset.mem_singleton.mp h) ▸ hi)

lemma capacity {L M : List (Finset ℕ)}
    (p : Certificate X S ∅ L (h+1)) (q : Certificate X S {a,a+d} M h)
    (s : T ⊆ X) (f : Free (T ∪ S)) :
    T.card ≤ h+1 ∧ (a ∉ T → a+d ∉ T → T.card+1 ≤ h+1) :=
  ⟨certify p s f (by simp),fun m n => Nat.add_le_add_right (certify q s f (outputs m n)) 1⟩

end Progression757.Chain
