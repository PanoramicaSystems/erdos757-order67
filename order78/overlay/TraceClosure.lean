/- Private experimental modification. Unbounded induction trial. -/
import SwapModel
/- Every trace falls into a verified restoration list. This yields the precise 21-point exclusion needed in the tight induction.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {A B H K L R D : sys} {s t : Mini} {f g : ℕ → ℝ} {k l m n : ℕ}
  {u v w i j a b p q x y z : ℝ} {e r I : link} {d : ℝ → ℕ}

def AllDenied (gs : List Grid) := ∀ K, Residual20 K → Shown gs K → False

theorem guard (direct : AllDenied direct20List) (swap : AllDenied swap20List)
    (push : AllDenied push20List) (arc : AllDenied arc20List) : Guard21 := by
  refine ⟨fun _ h => serve17 h,?_⟩
  intro K res tr
  cases tr with
  | direct sub lost dv h sp eq l r vec =>
    exact direct _ res (direct_model res sub lost dv h sp eq l r vec)
  | swap ct four side cap l r vec =>
    exact swap _ res (swap_model res ct four side cap l r vec)
  | push ct af bg sh new hv w =>
    exact push _ res (push_model res ct af bg sh new hv w)
  | arc hw size s eq =>
    exact arc _ res (arc_model hw size s eq)

theorem no21_of_guard (guard21 : Guard21) : No21Input := by
  intro H a d c n m t
  have nc : Noncubic H := by
    by_contra h
    unfold Noncubic at h
    push Not at h
    have count := Finset.sum_le_sum (s:=verts H) (f:=fun _ => (3:ℕ)) (g:=deg H) h
    rw [sum_deg_eq a.1,Finset.sum_const,smul_eq_mul,n,m] at count
    omega
  have al := Allowed.of_connected a d nc c.connected
  have he : Prior 68 := no_challenge.outer local_checked
  exact (no_challenge.inner local_checked he al c (by omega)
    (by rw [val_eq,n,m,t];omega)
    (by unfold S Num.s Num.z;rw [n,m,t];decide)).at21 ⟨n,m,t⟩ guard21

#print axioms guard
#print axioms no21_of_guard
end PA757.Review.Tables
