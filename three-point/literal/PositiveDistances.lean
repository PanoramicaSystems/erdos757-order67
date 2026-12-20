import Questions
import Progressions

/-! Direct comparison of distinct positive distances and signed differences,
and of sorted two-term sums and pair sums up to permutation. -/
namespace Questions757
open scoped Pointwise
open Progression757

variable {U F S : Finset ℝ} {z : ℝ}

theorem distance_iff : z ∈ distances U ↔ 0 < z ∧ z ∈ U - U := by
  rw [distances,Finset.mem_erase]
  constructor
  · rintro ⟨ne,h⟩
    obtain ⟨⟨x,y⟩,m,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a,b⟩ := Finset.mem_product.mp m
    change |x-y| ≠ 0 at ne
    refine ⟨lt_of_le_of_ne (abs_nonneg _) ne.symm,Finset.mem_sub.mpr ?_⟩
    rcases le_total y x with h|h
    · exact ⟨x,a,y,b,(abs_of_nonneg (sub_nonneg.mpr h)).symm⟩
    exact ⟨y,b,x,a,by rw [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr h)]⟩
  rintro ⟨p,h⟩
  obtain ⟨x,a,y,b,rfl⟩ := Finset.mem_sub.mp h
  exact ⟨p.ne',Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨a,b⟩,
    abs_of_pos p⟩⟩

noncomputable def opposite : ℝ ↪ ℝ := ⟨Neg.neg,neg_injective⟩

theorem signed_card (h : U.Nonempty) :
    (U - U).card = 2 * (distances U).card + 1 := by
  let D := distances U
  have switch {r : ℝ} (a : r ∈ U - U) : -r ∈ U - U := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp a
    exact Finset.mem_sub.mpr ⟨y,hy,x,hx,(neg_sub ..).symm⟩
  have neg {r : ℝ} : r ∈ D.map opposite ↔ r < 0 ∧ r ∈ U - U := by
    constructor
    · intro m
      obtain ⟨s,t,rfl⟩ := Finset.mem_map.mp m
      obtain ⟨p,q⟩ := distance_iff.mp t
      exact ⟨neg_neg_of_pos p,switch q⟩
    rintro ⟨p,q⟩
    exact Finset.mem_map.mpr ⟨-r,distance_iff.mpr ⟨neg_pos.mpr p,switch q⟩,neg_neg r⟩
  have eq : U - U = insert 0 (D ∪ D.map opposite) := by
    ext z
    rw [Finset.mem_insert,Finset.mem_union,neg]
    constructor
    · intro m
      rcases lt_trichotomy z 0 with p|p|p
      · exact Or.inr (Or.inr ⟨p,m⟩)
      · exact Or.inl p
      exact Or.inr (Or.inl (distance_iff.mpr ⟨p,m⟩))
    rintro (rfl|a|a)
    · obtain ⟨x,hx⟩ := h
      exact Finset.mem_sub.mpr ⟨x,hx,x,hx,sub_self _⟩
    · exact (distance_iff.mp a).2
    exact a.2
  have dis : Disjoint D (D.map opposite) := Finset.disjoint_left.mpr
    fun _ a b => lt_asymm (distance_iff.mp a).1 (neg.mp b).1
  have nz : (0 : ℝ) ∉ D ∪ D.map opposite := by
    intro m
    rcases Finset.mem_union.mp m with a|a
    · exact lt_irrefl _ (distance_iff.mp a).1
    exact lt_irrefl _ (neg.mp a).1
  rw [eq,Finset.card_insert_of_notMem nz,Finset.card_union_of_disjoint dis,
    Finset.card_map,two_mul]

theorem admissible_iff : admissible F ↔ Is45 (F : Set ℝ) := by
  have claim (A : Finset ℝ) (sz : A.card = 4) :
      5 ≤ (distances A).card ↔ 11 ≤ ((A : Set ℝ) - (A : Set ℝ)).ncard := by
    rw [← Finset.coe_sub,Set.ncard_coe_finset,signed_card (Finset.card_pos.mp (by omega))]
    omega
  constructor
  · intro p U sub sz
    have h := F.finite_toSet.subset sub
    have a : h.toFinset ⊆ F := fun _ m => sub (h.mem_toFinset.mp m)
    rw [Set.ncard_eq_toFinset_card _ h] at sz
    rw [← h.coe_toFinset]
    exact (claim _ sz).mp (p _ a sz)
  intro p U sub sz
  exact (claim _ sz).mpr (p _ (Finset.coe_subset.mpr sub) (by simpa using sz))

theorem sums_iff : uniqueSums S ↔ IsSidon (S : Set ℝ) := by
  constructor
  · intro h x hx z hz y hy t ht e
    have sorted (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) :
        ∃ u ∈ S, ∃ v ∈ S, u ≤ v ∧ u + v = a + b ∧
          ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
      rcases le_total a b with l|l
      · exact ⟨_,ha,_,hb,l,rfl,.inl ⟨rfl,rfl⟩⟩
      exact ⟨_,hb,_,ha,l,add_comm ..,.inr ⟨rfl,rfl⟩⟩
    obtain ⟨a,ha,b,hb,l,f,p⟩ := sorted x y hx hy
    obtain ⟨c,hc,d,hd,k,g,q⟩ := sorted z t hz ht
    obtain ⟨rfl,rfl⟩ := h a ha b hb c hc d hd l k (f.trans (e.trans g.symm))
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  intro h a ha b hb c hc d hd l k e
  rcases h a ha c hc b hb d hd e with m|⟨rfl,rfl⟩
  · exact m
  exact ⟨le_antisymm l k,le_antisymm k l⟩

theorem largest_iff {m : ℕ} : largest F m ↔
    (∃ S ⊆ F, IsSidon (S : Set ℝ) ∧ S.card = m) ∧
    (∀ T ⊆ F, IsSidon (T : Set ℝ) → T.card ≤ m) := by
  constructor
  · rintro ⟨⟨S,a,b,c⟩,bound⟩
    exact ⟨⟨S,a,sums_iff.mp b,c⟩,fun T t h => bound ⟨T,t,sums_iff.mpr h,rfl⟩⟩
  rintro ⟨⟨S,a,b,c⟩,bound⟩
  refine ⟨⟨S,a,sums_iff.mpr b,c⟩,?_⟩
  rintro _ ⟨T,t,h,rfl⟩
  exact bound T t (sums_iff.mp h)

end Questions757

#print axioms Questions757.admissible_iff
#print axioms Questions757.largest_iff
