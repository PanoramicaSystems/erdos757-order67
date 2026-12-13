import Abstain
/- Meet all joins and an outside mark leaving one piece free.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

theorem avoid_cover (a : InA H) (sp : Splits H m F) (pc : Pieces F (remark H F m))
    (bill : cost H m ≤ 69) (hc : C ∈ comps F) (hz : z ∈ verts C) (mz : 0 < m z)
    (hx : x ∈ verts H) (mx : 0 < m x) (out : x ∉ verts C) :
    CanMeet (F \ C) (({{x}}:sys) ∪ (H \ F)) := by
  classical
  let D : sys := {{x}} ∪ (H \ F)
  have h : UsesMarks F (remark H F m) D := by
    have u : UsesMarks H m {{x}} := by simpa [singles] using single_pair_marks hx hx mx mx
    exact u.add_joins sp
  obtain ⟨g,s,opts,hit,_⟩ := hall_capacity (D:=D) (fun e => (meetingPieces F e).erase C)
    (capacity (remark H F m)) (fun _ => avoid_hall a sp pc bill hc hz mz hx mx out)
  have loc : ∀ A ∈ comps F, CanMeet A (g A) := by
    intro A ha
    exact pc.permits h A ha _ (fun _ he => (opts A _ he).1)
      (fun _ he => (Finset.mem_erase.mp (opts A _ he).2).2) (s A)
  unfold CanMeet at loc
  choose! T ht hd using loc
  let Y := ((comps F).erase C).biUnion T
  have sub : ∀ A ∈ comps F, A ≠ C → T A ⊆ Y := fun A ha ne _ hy =>
    Finset.mem_biUnion.mpr ⟨A,Finset.mem_erase.mpr ⟨ne,ha⟩,hy⟩
  have cover : IsTransversal (F \ C) Y := by
    intro e he
    obtain ⟨ef,nc⟩ := Finset.mem_sdiff.mp he
    have h : e ∈ (comps F).biUnion id := by rw [biUnion_comps pc.a.inA.edges_nonempty];exact ef
    obtain ⟨A,ha,ea⟩ := Finset.mem_biUnion.mp h
    have ne : A ≠ C := fun eq => nc (eq ▸ (show e ∈ A from ea))
    exact isTransversal_mono (sub A ha ne) (ht A ha).1 e ea
  have size : Y.card ≤ tau (F \ C) := by
    have sum := closed_tau_split pc.a.inA (isClosedIn_of_mem_comps hc)
    rw [tau_eq_sum_comps pc.a.inA.edges_nonempty,← Finset.sum_erase_add _ _ hc] at sum
    apply Finset.card_biUnion_le.trans
    have eq : ∑ A ∈ (comps F).erase C, (T A).card = ∑ A ∈ (comps F).erase C, tau A :=
      Finset.sum_congr rfl fun A ha => (ht A (Finset.mem_erase.mp ha).2).2
    rw [eq]
    rw [Nat.add_comm] at sum
    exact (Nat.add_right_cancel sum.symm).le
  refine ⟨Y,⟨cover,le_antisymm size (tau_le_card cover)⟩,?_⟩
  intro e he
  obtain ⟨A,ha,ea⟩ := hit e he
  obtain ⟨ne,ha⟩ := Finset.mem_erase.mp ha
  have hA := meetingPieces_subset F e ha
  exact isTransversal_mono (sub A hA ne) (hd A hA) e ea

#print axioms avoid_cover
end PA757.Review.Psi
