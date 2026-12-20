import OPL.Liu757.Blocks

/-!
## Displayed covers and four-cycles

The three rows and the selected covers are from the supplied
audit-forward/boundary-graph.md. Label 9 is written 0. Lean verifies
the listed covers, which pairs they cover, and the four-cycle conclusion.
The proof does not assume this list exhausts all covers.
-/

namespace Review757.Table
open Liu757 OpenProblemsLab.HY
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def offers : Fin 3 → Family (Fin 9)
  | 0 => {{3,4,5},{3,4,8},{3,4,0},{3,6,0},{3,7,8},{3,8,0},{4,5,6},{4,5,7},{1,2,6,0},{1,2,7,8}}
  | 1 => {{3,4,0},{3,5,8},{3,6,7},{3,6,8},{3,6,0},{3,8,0},{4,5,7},{1,2,6,7},{1,2,6,8},{1,2,6,0}}
  | 2 => {{3,4,8},{3,6,8},{3,8,0},{4,5,8},{4,7,8},{5,6,8},{5,8,0},{6,7,8},{7,8,0},{1,2,5,0},{1,2,6,7}}

def neighbors : Fin 3 → Fin 9 → Finset (Fin 9)
  | 0, 0 => {5,7}
  | 0, 1 => {3,4,5}
  | 0, 2 => {3,4,5}
  | 0, 3 => {1,2}
  | 0, 4 => {1,2}
  | 0, 5 => {0,1,2,8}
  | 0, 6 => {7,8}
  | 0, 7 => {0,6}
  | 0, 8 => {5,6}
  | 1, 0 => {5,7}
  | 1, 1 => {3,4,5}
  | 1, 2 => {3,4,5}
  | 1, 3 => {1,2}
  | 1, 4 => {1,2,6,8}
  | 1, 5 => {0,1,2,6}
  | 1, 6 => {4,5}
  | 1, 7 => {0,8}
  | 1, 8 => {4,7}
  | 2, 0 => {4,6}
  | 2, 1 => {3,4,8}
  | 2, 2 => {3,4,8}
  | 2, 3 => {1,2,5,7}
  | 2, 4 => {0,1,2,6}
  | 2, 5 => {3,7}
  | 2, 6 => {0,4}
  | 2, 7 => {3,5}
  | 2, 8 => {1,2}

theorem payments : ∀ t, ∀ S ∈ offers t,
    (S.card = 3 ∨ (S.card = 4 ∧ 1 ∈ S ∧ 2 ∈ S)) ∧
    ∀ e ∈ Block.base t, (e ∩ S).Nonempty := by decide +kernel

theorem obstruction : ∀ t i j, i ≠ j → j ∉ neighbors t i →
    ∃ S ∈ offers t, i ∈ S ∧ j ∈ S := by decide +kernel

theorem square : ∀ t i j, i ≠ j → ({i,j} : Finset (Fin 9)) ≠ {1,2} →
    ∀ k ∈ neighbors t i ∩ neighbors t j, ∀ l ∈ neighbors t i ∩ neighbors t j,
    k ≠ l → ({k,l} : Finset (Fin 9)) ≠ {1,2} →
      t = 1 ∧ ∃ p ∈ ({1,2} : Finset (Fin 9)),
      (({i,j} : Finset (Fin 9)) = {p,6} ∧ ({k,l} : Finset (Fin 9)) = {4,5}) ∨
      (({k,l} : Finset (Fin 9)) = {p,6} ∧ ({i,j} : Finset (Fin 9)) = {4,5}) := by
  decide +kernel

def perm : Fin 9 → Fin 9
  | 0 => 8
  | 1 => 2
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 4
  | 6 => 6
  | 7 => 7
  | 8 => 0

theorem autoRow : (Block.base 1).image (Finset.image perm) = Block.base 1 := by decide +kernel

end Review757.Table
