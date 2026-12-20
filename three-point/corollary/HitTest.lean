import OPL.Liu757.Core

/-!
## A verified test ruling out a small cover

Choose a point of the first edge and remove the edges containing it.
Used for the fourteen-point example and the finite chain certificates.
-/

namespace Review757
open OpenProblemsLab.HY

def noCover : ℕ → List (Finset ℕ) → Bool
  | 0, es => !es.isEmpty
  | _+1, [] => false
  | k+1, e :: es => decide (∀ i ∈ e, noCover k (es.filter (fun d => decide (i ∉ d))) = true)

theorem noCover_sound {k : ℕ} {es : List (Finset ℕ)} {T : Finset ℕ}
    (test : noCover k es = true) (tr : IsTransversal es.toFinset T) : k < T.card := by
  induction k generalizing es T with
  | zero =>
    cases es with
    | nil => simp [noCover] at test
    | cons e es =>
      obtain ⟨i,hi⟩ := tr e (by simp)
      exact Finset.card_pos.mpr ⟨i,(Finset.mem_inter.mp hi).2⟩
  | succ k ih =>
    cases es with
    | nil => simp [noCover] at test
    | cons e es =>
      obtain ⟨i,hi⟩ := tr e (by simp)
      obtain ⟨ie,it⟩ := Finset.mem_inter.mp hi
      simp only [noCover,decide_eq_true_eq] at test
      have t : IsTransversal (es.filter (fun d => decide (i ∉ d))).toFinset (T.erase i) := by
        intro d hd
        obtain ⟨m,n⟩ := List.mem_filter.mp (List.mem_toFinset.mp hd)
        obtain ⟨j,hj⟩ := tr d (List.mem_toFinset.mpr (List.mem_cons_of_mem e m))
        obtain ⟨jd,jt⟩ := Finset.mem_inter.mp hj
        exact ⟨j,Finset.mem_inter.mpr ⟨jd,Finset.mem_erase.mpr
          ⟨fun eq => of_decide_eq_true n (eq ▸ jd),jt⟩⟩⟩
      have l := ih (test i ie) t
      have := Finset.card_erase_add_one it
      omega

end Review757
