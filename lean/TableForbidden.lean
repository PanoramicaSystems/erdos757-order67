import TableMasks
/- Rejection witnesses for both forbidden configurations.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

def distinct (n m : ℕ) (w : Row) :=
  decide (w.length = m) && decide w.Nodup && (w.all fun i => i < n)

noncomputable def names (m : ℕ) (f : ℕ → ℝ) (w : Row) (i : Fin m) :=
  f (entry w i.val)

theorem distinct.inj (h : distinct n m w) (inj : Set.InjOn f ↑(Finset.range n)) :
    Function.Injective (names m f w) := by
  simp only [distinct,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨eq,nd⟩,low⟩ := h
  have sm (i : Fin m) : i.val < w.length := by rw [eq];exact i.isLt
  have small (i : Fin m) : entry w i.val ∈ Finset.range n := by
    apply Finset.mem_range.mpr
    have hi : entry w i.val ∈ w := by
      unfold entry; rw [List.getElem?_eq_getElem (sm i)]
      exact List.getElem_mem (sm i)
    exact of_decide_eq_true (List.all_eq_true.mp low _ hi)
  intro i j e
  apply Fin.ext
  exact (List.Nodup.getD_inj (fallback:=0) (sm i) (sm j) nd).mp (inj (small i) (small j) e)

def spokeGrid : Grid := [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[2,4,6]]
def ringGrid : Grid := [[0,2,3],[1,3,4],[0,4,5],[1,5,6],[0,6,7],[1,7,2]]

def fWitness (n : ℕ) (G : Grid) (w : Row) :=
  distinct n 7 w && includes G (rename (entry w) spokeGrid)
def qWitness (n : ℕ) (G : Grid) (w : Row) :=
  distinct n 8 w && includes G (rename (entry w) ringGrid)

theorem fWitness.deny (h : fWitness n G w) (inj : Set.InjOn f ↑(Finset.range n))
    (free : F7Free (build f G)) : False := by
  obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp h
  have sb := includes.sound (f:=f) b
  rw [build_rename] at sb
  simp [spokeGrid,Finset.insert_subset_iff,-build_mem] at sb
  exact free _ (distinct.inj a inj) sb

theorem qWitness.deny (h : qWitness n G w) (inj : Set.InjOn f ↑(Finset.range n))
    (free : NoQ8 (build f G)) : False := by
  obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp h
  have sb := includes.sound (f:=f) b
  rw [build_rename] at sb
  simp [ringGrid,Finset.insert_subset_iff,-build_mem] at sb
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := sb
  exact free _ (distinct.inj a inj) a₁ a₂ a₃ a₄ a₅ a₆

#print axioms fWitness.deny
#print axioms qWitness.deny
end PA757.Review.Tables
