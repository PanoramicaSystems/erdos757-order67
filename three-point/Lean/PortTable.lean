import OPL.Liu757.Blocks
/- Full completion lists, extending the sublists in Contacts.lean. -/
namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000
private def triples (t : Fin 3) (h : Fin 9) : Family (Fin 9) :=
  match t with
  | 0 => if h = 1 then
           {{3,4,5},{3,4,8},{3,4,0},{3,6,0},{3,7,8},{3,8,0},{4,5,6},{4,5,7},{5,6,7},{5,6,0},{5,7,8}}
         else
           {{3,4,5},{3,4,8},{3,4,0},{3,6,0},{3,7,8},{3,8,0},{4,5,6},{4,5,7},{4,6,8},{4,6,0},{4,7,8},{4,7,0}}
  | 1 => if h = 1 then
           {{3,4,0},{3,5,8},{3,6,7},{3,6,8},{3,6,0},{3,8,0},{4,5,7},{5,6,7},{5,6,8},{5,6,0},{5,7,8}}
         else
           {{3,4,0},{3,5,8},{3,6,7},{3,6,8},{3,6,0},{3,8,0},{4,5,7},{4,6,7},{4,6,8},{4,6,0},{4,7,0}}
  | 2 => if h = 1 then
           {{3,4,8},{3,6,8},{3,8,0},{4,5,7},{4,5,8},{4,5,0},{4,6,7},{4,7,8},{5,6,8},{5,8,0},{6,7,8},{7,8,0}}
         else
           {{3,4,8},{3,5,0},{3,6,7},{3,6,8},{3,6,0},{3,8,0},{4,5,8},{4,7,8},{5,6,8},{5,8,0},{6,7,8},{7,8,0}}

theorem portTable : ∀ t, ∀ i ∈ Block.interior, ∀ j ∈ Block.interior,
    ∃ h ∈ ({1,2} : Finset (Fin 9)), ∃ T ∈ triples t h, i ∈ T ∧ j ∈ T := by
  decide +kernel

theorem portSound : ∀ t, ∀ h ∈ ({1,2} : Finset (Fin 9)), ∀ T ∈ triples t h,
    T.card = 3 ∧ ∀ e ∈ Block.base t, (e ∩ insert h T).Nonempty := by
  decide +kernel

theorem onePort {t : Fin 3} {g : Fin 9 → ℕ} {x y : ℕ}
    (u : x ∈ Block.inside g) (v : y ∈ Block.inside g) :
    ∃ a, (a = g 1 ∨ a = g 2) ∧ ∃ T : Finset ℕ, T.card ≤ 3 ∧ x ∈ T ∧ y ∈ T ∧
      IsTransversal (Block.edges g t) (insert a T) := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp u
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp v
  obtain ⟨h,hh,S,hs,si,sj⟩ := portTable t i hi j hj
  obtain ⟨sc,cover⟩ := portSound t h hh S hs
  refine ⟨g h,?_,S.image g, Finset.card_image_le.trans sc.le,
    Finset.mem_image_of_mem g si,Finset.mem_image_of_mem g sj,?_⟩
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl|rfl <;> simp
  intro e he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨w,hw⟩ := cover _ hf
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hw
  refine ⟨g w,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ a,?_⟩⟩
  rw [← Finset.image_insert]
  exact Finset.mem_image_of_mem _ b

theorem bothPorts {t : Fin 3} {g : Fin 9 → ℕ} {T : Finset ℕ}
    (u : g 1 ∈ T) (v : g 2 ∈ T) :
    ∃ U : Finset ℕ, U.card ≤ T.card + 2 ∧ T ⊆ U ∧ IsTransversal (Block.edges g t) U := by
  have table : ∀ t : Fin 3, ∃ i j : Fin 9, ∀ e ∈ Block.base t,
      (1 : Fin 9) ∈ e ∨ 2 ∈ e ∨ i ∈ e ∨ j ∈ e := by decide +kernel
  obtain ⟨i,j,h⟩ := table t
  refine ⟨insert (g i) (insert (g j) T),?_,(Finset.subset_insert ..).trans (Finset.subset_insert ..),?_⟩
  · have := Finset.card_insert_le (g i) (insert (g j) T)
    have := Finset.card_insert_le (g j) T
    omega
  intro e he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  rcases h f hf with a|a|a|a
  all_goals exact ⟨_,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem g a,by simp [u,v]⟩⟩
