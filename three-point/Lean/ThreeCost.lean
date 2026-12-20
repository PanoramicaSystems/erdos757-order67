import OPL.Liu757.Core

namespace Descent
open Liu757 OpenProblemsLab.HY

/-- A transversal must meet the all-fresh edge. If this were its only
extra point, removing it would leave a minimum transversal of the old
family. Such a minimum misses both remaining new edges, and no single
fresh point can meet both of them. -/
theorem three_cost {E : Family ℕ} {x y z a b t : ℕ} (hc : Clean E)
    (bx : ¬ Available E x) (byy : ¬ Available E y) (bz : ¬ Available E z)
    (fresh : Disjoint ({a,b,t} : Finset ℕ) (verts E))
    (nd : [a,b,t,x,y,z].Nodup) :
    τ E + 2 ≤ τ (insert {t,a,b} (insert {b,x,z} (insert {a,x,y} E))) := by
  let G : Family ℕ := insert {t,a,b} (insert {b,x,z} (insert {a,x,y} E))
  have cleanG : Clean G := by
    intro e he
    simp only [G,Finset.mem_insert] at he
    rcases he with rfl|rfl|rfl|he
    · exact Finset.insert_nonempty ..
    · exact Finset.insert_nonempty ..
    · exact Finset.insert_nonempty ..
    exact hc e he
  change τ E + 2 ≤ τ G
  by_contra hsmall
  obtain ⟨T,hit,sz⟩ := cleanG.opt
  obtain ⟨w,hw⟩ := hit {t,a,b} (Finset.mem_insert_self ..)
  obtain ⟨hwe,hwt⟩ := Finset.mem_inter.mp hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at hwe
  have hwnew : w ∉ verts E := Finset.disjoint_left.mp fresh (by simp; grind)
  have old : IsTransversal E (T.erase w) := by
    intro e he
    obtain ⟨u,hu⟩ := hit e (by simp [G,he])
    obtain ⟨hue,hut⟩ := Finset.mem_inter.mp hu
    have hne : u ≠ w := fun h => hwnew (h ▸ subset_verts he hue)
    exact ⟨u,Finset.mem_inter.mpr ⟨hue,Finset.mem_erase.mpr ⟨hne,hut⟩⟩⟩
  have mn : Minimum E (T.erase w) := by
    have hl := tau_le old
    have hu := Finset.card_erase_add_one hwt
    exact ⟨old,by omega⟩
  have avoid (u : ℕ) (h : ¬ Available E u) (hne : u ≠ w) : u ∉ T :=
    fun hmem => h ⟨_,mn,Finset.mem_erase.mpr ⟨hne,hmem⟩⟩
  simp [List.nodup_cons] at nd
  have nx := avoid x bx (by grind)
  have ny := avoid y byy (by grind)
  have nz := avoid z bz (by grind)
  have must (u : ℕ) (hu : u ∈ ({a,b,t} : Finset ℕ)) (hut : u ∈ T) : u = w := by
    by_contra hne
    exact Finset.disjoint_left.mp fresh hu (mn.sub (Finset.mem_erase.mpr ⟨hne,hut⟩))
  obtain ⟨i,hi⟩ := hit {a,x,y} (by simp [G])
  obtain ⟨j,hj⟩ := hit {b,x,z} (by simp [G])
  simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton] at hi hj
  have ha := must a (by simp) (by grind)
  have hb := must b (by simp) (by grind)
  grind

end Descent
