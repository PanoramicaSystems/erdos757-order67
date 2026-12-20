import PositiveDistances
import SurvivingPaths
import Sharpness

/-! Restate the restricted result using five distinct positive distances,
paths in the fixed graph, and unique two-term sums including doubles. -/
namespace Questions757
open Progression757 Descent

variable {F C : Finset ℝ}

theorem ap_graph (x y : ℝ) :
    apAdjacent F x y ↔ x ≠ y ∧ ∃ e ∈ apEdges F, x ∈ e ∧ y ∈ e := by
  constructor
  · rintro ⟨ne,a,ha,b,hb,c,hc,l,r,eq,p,q⟩
    exact ⟨ne,_,mem_apEdges.mpr ⟨a,b,c,ha,hb,hc,l,r,eq,rfl⟩,p,q⟩
  rintro ⟨ne,e,h,p,q⟩
  obtain ⟨a,b,c,ha,hb,hc,l,r,eq,rfl⟩ := mem_apEdges.mp h
  exact ⟨ne,a,ha,b,hb,c,hc,l,r,eq,p,q⟩

theorem cut_iff :
    (∃ C, separates (apAdjacent F) F C ∧ C.card ≤ 3) ↔
    ∃ X Y, Transfer.Cut (apEdges F) F X Y := by
  constructor
  · rintro ⟨C,h,sz⟩
    obtain ⟨X,Y,⟨a,b,n,m,d,p⟩,rfl⟩ := to_sides ap_graph h
    exact ⟨X,Y,a,b,n,m,d,p,sz⟩
  rintro ⟨X,Y,a,b,n,m,d,p,sz⟩
  exact ⟨_,from_sides ap_graph (X := X) (Y := Y) ⟨a,b,n,m,d,p⟩,sz⟩

theorem arithmetic_question (n : ℕ) (big : 14 < n) :
    IsLeast (possible n) ((5*n + 11) / 9) := by
  have exact' := exact_restricted n big
  constructor
  · obtain ⟨W,X,Y,c,h,k,s⟩ := exact'.1
    exact ⟨W,c,admissible_iff.mpr h,cut_iff.mpr ⟨X,Y,k⟩,largest_iff.mpr s⟩
  rintro _ ⟨W,c,h,k,s⟩
  obtain ⟨X,Y,p⟩ := cut_iff.mp k
  exact exact'.2 ⟨W,X,Y,c,admissible_iff.mp h,p,largest_iff.mp s⟩

/-- This characterizes the value by ceiling, independently of division notation. -/
theorem arithmetic_ceiling (n : ℕ) (big : 14 < n) :
    ∃ m, IsLeast (possible n) m ∧ IsLeast {k : ℕ | 5*n + 3 ≤ 9*k} m := by
  refine ⟨_,arithmetic_question n big,?_,?_⟩
  · change 5*n+3 ≤ 9*((5*n+11)/9)
    omega
  intro k hk
  change 5*n+3 ≤ 9*k at hk
  omega

theorem thirty_two : IsLeast (possible 32) 19 :=
  arithmetic_question 32 (by decide)

/-- A set breaking this size guarantee must stay connected after every
deletion of at most three points, irrespective of which progressions survive. -/
theorem forces_paths {m : ℕ} (a : admissible F) (n : 14 < F.card) (s : largest F m)
    (small : 9*m < 5*F.card+3) (sub : C ⊆ F) (size : C.card ≤ 3)
    {x y : ℝ} (u : x ∈ F \ C) (v : y ∈ F \ C) :
    Relation.ReflTransGen (step (apAdjacent F) F C) x y := by
  by_contra no
  have pos : m ∈ possible F.card :=
    ⟨F,rfl,a,⟨C,⟨sub,x,u,y,v,no⟩,size⟩,s⟩
  have k := (arithmetic_question _ n).2 pos
  change (5*F.card+11)/9 ≤ m at k
  omega

end Questions757
#print axioms Questions757.arithmetic_question
#print axioms Questions757.arithmetic_ceiling
#print axioms Questions757.thirty_two
#print axioms Questions757.forces_paths
