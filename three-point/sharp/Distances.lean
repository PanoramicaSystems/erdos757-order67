import Capacity
import Numerical

/-!
## Five positive distances from the sorted four-point test

The three successive gaps are p,q,r. When an outer gap equals the sum
of the other two, the second or third clause of Good guarantees that
the two shorter gaps are distinct.
-/
namespace Progression757.Chain
open Review757
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {X Y S T V : Finset ℕ} {x y z a b c d h k n : ℕ}

open scoped Pointwise

lemma takeLow (c : X.card = n+1) :
    ∃ a ∈ X, ∃ Y ⊆ X, Y.card = n ∧ ∀ b ∈ Y, a < b := by
  have ne : X.Nonempty := Finset.card_pos.mp (by omega)
  have m := X.min'_mem ne
  exact ⟨_,m,_,Finset.erase_subset _ X,by rw [Finset.card_erase_of_mem m,c]; omega,
    fun _ => X.min'_lt_of_mem_erase_min' ne⟩

lemma four (c : X.card = 4) :
    ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, ∃ d ∈ X, a < b ∧ b < c ∧ c < d := by
  obtain ⟨a,ha,A,subA,sA,nextA⟩ := takeLow c
  obtain ⟨b,hb,B,subB,sB,nextB⟩ := takeLow sA
  obtain ⟨c,hc,C,subC,sC,nextC⟩ := takeLow sB
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  exact ⟨a,ha,b,subA hb,c,subA (subB hc),d,subA (subB (subC hd)),
    nextA _ hb,nextB _ hc,nextC _ hd⟩

private lemma count {D : Finset ℤ} (zero : 0 ∈ D) (flip : ∀ i ∈ D, -i ∈ D)
    {p q r s t : ℤ} (hp : p ∈ D) (hq : q ∈ D) (hr : r ∈ D) (hs : s ∈ D) (ht : t ∈ D)
    (pos : 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s ∧ 0 < t)
    (sep : p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ p ≠ t ∧ q ≠ r ∧ q ≠ s ∧ q ≠ t ∧
      r ≠ s ∧ r ≠ t ∧ s ≠ t) : 11 ≤ D.card := by
  let L := [0,p,q,r,s,t,-p,-q,-r,-s,-t]
  have n : L.Nodup := by
    simp [L,List.nodup_cons]
    omega
  have sub : L.toFinset ⊆ D := by
    intro i hi
    simp only [L,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | assumption | apply flip; assumption
  have k := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup n] at k
  exact k

lemma distinctDistances (g : Good X) (c : X.card = 4) :
    11 ≤ (X.map toZ - X.map toZ).card := by
  obtain ⟨a,ha,b,hb,u,hu,d,hd,ab,bu,ud⟩ := four c
  obtain ⟨ne,l,r⟩ := g a ha b hb u hu d hd ab bu ud
  let D := X.map toZ - X.map toZ
  have dif : ∀ i ∈ X, ∀ j ∈ X, (i : ℤ) - j ∈ D := fun i hi j hj =>
    Finset.mem_sub.mpr ⟨toZ i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,toZ j,
      Finset.mem_map.mpr ⟨j,hj,rfl⟩,rfl⟩
  have zero : (0 : ℤ) ∈ D := by simpa using dif a ha a ha
  have flip : ∀ i ∈ D, -i ∈ D := by
    intro i hi
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp hi
    exact Finset.mem_sub.mpr ⟨y,hy,x,hx,(neg_sub x y).symm⟩
  have p := dif b hb a ha
  have q := dif u hu b hb
  have w := dif d hd u hu
  have pq := dif u hu a ha
  have qw := dif d hd b hb
  have all := dif d hd a ha
  by_cases i : a+d = 2*u
  · exact count zero flip p q w qw all (by omega) (by omega)
  by_cases j : a+d = 2*b
  · exact count zero flip p q w pq all (by omega) (by omega)
  exact count zero flip p w pq qw all (by omega) (by omega)

theorem Good.admissible (g : Good X) : Is45 (X.map toR : Set ℝ) := by
  apply real_admissible
  intro S hs
  obtain ⟨sub,c⟩ := Finset.mem_powersetCard.mp hs
  exact distinctDistances (g.sub sub) c

end Progression757.Chain
