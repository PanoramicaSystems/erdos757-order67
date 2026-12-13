import Final67
/- A second statement in direct language. The summands in each pair are weakly ordered.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open Erdos757EightFifteenths
open scoped Pointwise
namespace PA757.Review

/-- Distances from all strictly increasing pairs. -/
noncomputable def distances (B : Finset ℝ) : Finset ℝ :=
  B.biUnion fun a => (B.filter (a < ·)).image (fun b => b - a)

def fiveOnFour (A : Finset ℝ) : Prop :=
  ∀ B ⊆ A, B.card = 4 → 5 ≤ (distances B).card

/-- Repetition is allowed in both pairs. -/
def uniqueSums (T : Finset ℝ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a ≤ b → c ≤ d →
    a + b = c + d → a = c ∧ b = d

variable {A B T : Finset ℝ} {x : ℝ}

theorem mem_distances : x ∈ distances B ↔ x ∈ (↑B : Set ℝ) - ↑B ∧ 0 < x := by
  simp only [distances,Finset.mem_biUnion,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨a,ha,b,⟨hb,lt⟩,rfl⟩
    exact ⟨Set.mem_sub.mpr ⟨b,hb,a,ha,rfl⟩,sub_pos.mpr lt⟩
  rintro ⟨h,pos⟩
  obtain ⟨b,hb,a,ha,rfl⟩ := Set.mem_sub.mp h
  exact ⟨a,ha,b,⟨hb,sub_pos.mp pos⟩,rfl⟩

theorem signed_bound : ((↑B : Set ℝ) - ↑B).ncard ≤ 2 * (distances B).card + 1 := by
  let P := distances B
  let N := P.image Neg.neg
  have sub : (↑B : Set ℝ) - ↑B ⊆ (↑(insert 0 (P ∪ N)) : Set ℝ) := by
    intro y hy
    apply Finset.mem_insert.mpr
    rcases lt_trichotomy y 0 with neg|zero|pos
    · obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_sub.mp hy
      have d : b-a ∈ P := mem_distances.mpr
        ⟨Set.mem_sub.mpr ⟨b,hb,a,ha,rfl⟩,sub_pos.mpr (sub_neg.mp neg)⟩
      exact .inr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,d,neg_sub b a⟩))
    · exact .inl zero
    exact .inr (Finset.mem_union_left _ (mem_distances.mpr ⟨hy,pos⟩))
  have u := Set.ncard_le_ncard sub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at u
  have := Finset.card_insert_le 0 (P ∪ N)
  have := Finset.card_union_le P N
  have ne : N.card ≤ P.card := Finset.card_image_le
  change _ ≤ 2 * P.card + 1
  omega

theorem five_iff : fiveOnFour A ↔ Is45 ↑A := by
  constructor
  · intro h C sub card
    have fin := A.finite_toSet.subset sub
    obtain ⟨B,rfl⟩ : ∃ B : Finset ℝ, (↑B : Set ℝ) = C := ⟨fin.toFinset,fin.coe_toFinset⟩
    have ne := Set.nonempty_of_ncard_ne_zero (s:=(↑B : Set ℝ)) (by omega)
    rw [Set.ncard_coe_finset] at card
    obtain ⟨P,hp,sz⟩ := Finset.exists_subset_card_eq (h B (Finset.coe_subset.mp sub) card)
    exact FiniteCheck.eleven_of_positive fin ne sz
      (fun _ hx => (mem_distances.mp (hp hx)).2) (fun _ hx => (mem_distances.mp (hp hx)).1)
  intro h B sub card
  have := h ↑B (Finset.coe_subset.mpr sub) (by rw [Set.ncard_coe_finset,card])
  have := signed_bound (B:=B)
  omega

theorem sums_iff : uniqueSums T ↔ IsSidon (T : Set ℝ) := by
  constructor
  · intro h a ha c hc b hb d hd eq
    rcases le_total a b with ab|ba <;> rcases le_total c d with cd|dc
    · exact .inl (h a ha b hb c hc d hd ab cd eq)
    · exact .inr (h a ha b hb d hd c hc ab dc (eq.trans (add_comm ..)))
    · exact .inr (h b hb a ha c hc d hd ba cd ((add_comm ..).trans eq)).symm
    exact .inl (h b hb a ha d hd c hc ba dc
      ((add_comm ..).trans (eq.trans (add_comm ..)))).symm
  intro h a ha b hb c hc d hd ab cd eq
  rcases h a ha c hc b hb d hd eq with p|⟨rfl,rfl⟩
  · exact p
  exact ⟨le_antisymm ab cd,le_antisymm cd ab⟩

/-- Sharp order-67 result, stated entirely in terms of finite sets of reals. -/
theorem sharp67 :
    (∀ A : Finset ℝ, fiveOnFour A → A.card = 67 →
      ∃ T ⊆ A, T.card = 38 ∧ uniqueSums T) ∧
    (∃ A : Finset ℝ, fiveOnFour A ∧ A.card = 67 ∧ ∀ T ⊆ A, uniqueSums T → T.card ≤ 38) := by
  constructor
  · intro A h n
    obtain ⟨T,t,m,s⟩ := sidon38 A (five_iff.mp h) n
    exact ⟨T,t,m,sums_iff.mpr s⟩
  obtain ⟨A,h,n,u⟩ := exact67.2
  refine ⟨A,five_iff.mpr h,n,?_⟩
  intro T t s
  simpa only [Set.ncard_coe_finset] using u ↑T (Finset.coe_subset.mpr t) (sums_iff.mp s)

#print distances
#print fiveOnFour
#print uniqueSums
#check @sharp67
#print axioms sharp67
end PA757.Review
