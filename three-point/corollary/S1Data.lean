import Numerical

/-!
## The order 14 example

Numerical example S1 of Salavatov, from Christopher Gilson and contributors,
Open Problems Lab, erdos757/slack/blocks.py at fe9f14889fbc6274c1eddd67692e3d750474b152,
also given in the supplied Erdos757-Checks.py. The finite tests here are
kernel calculations for this one example. No other proof uses this file
except the verification of the endpoint.
-/

namespace Review757.S1
open Liu757 OpenProblemsLab.HY Progression757
open scoped Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def V : Finset ℕ := {0,106,195,212,229,290,390,408,454,458,474,490,500,526}

def left : List (Finset ℕ) :=
  [{0,106,212},{0,195,390},{0,229,458},{195,212,229}]

def right : List (Finset ℕ) :=
  [{106,290,474},{290,390,490},{290,408,526},{390,458,526},
   {408,454,500},{454,490,526},{458,474,490},{474,500,526}]

def H : Family ℕ := (left ++ right).toFinset

theorem size : V.card = 14 := by decide +kernel
theorem edgeCount : H.card = 12 := by decide +kernel
theorem supported : verts H = V := by decide +kernel
theorem separated :
    H = left.toFinset ∪ right.toFinset ∧ Disjoint left.toFinset right.toFinset ∧
    left.toFinset.card = 4 ∧ right.toFinset.card = 8 ∧
    verts left.toFinset ∩ verts right.toFinset = {106,390,458} := by decide +kernel

theorem differences :
    ∀ U ∈ V.powersetCard 4, 11 ≤ (U.map toZ - U.map toZ).card := by decide +kernel

theorem allTriples : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a < b → b < c → a + c = 2*b →
    ({a,b,c} : Finset ℕ) ∈ H := by decide +kernel

end Review757.S1
