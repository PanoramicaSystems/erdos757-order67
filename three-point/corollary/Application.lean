import Eight
import Relabel
import Completion

/-! A separate application to finite real sets.
Progression edges and Sidon sets use the definitions in Progressions.lean.
Deleting vertices of the graph retains all remaining pairs of each original edge. -/
namespace Progression757
open OpenProblemsLab.HY Liu757

variable {F X Y S : Finset ℝ}

theorem ap_inQ (h : Is45 (F : Set ℝ)) : InQ (apEdges F) :=
  ⟨⟨fun _ m => (apEdges_spec m).2,apEdges_linear h⟩,
    apEdges_F7Free h,apEdges_Q8Free h,fun _ sub ne => card_add_two_le h sub ne⟩

theorem supp_subset : verts (apEdges F) ⊆ F := by
  intro i hi
  obtain ⟨e,he,ie⟩ := mem_verts.mp hi
  exact (apEdges_spec he).1 ie

theorem sidon_of_cover (h : Is45 (F : Set ℝ)) {T : Finset ℝ}
    (c : IsTransversal (apEdges F) T) : IsSidon ((F \ T : Finset ℝ) : Set ℝ) := by
  apply isSidon_of_free h Finset.sdiff_subset
  intro x hx y hy z hz xy yz e
  have p := mem_apEdges.mpr ⟨x,y,z,(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hy).1,
    (Finset.mem_sdiff.mp hz).1,xy,yz,e,rfl⟩
  obtain ⟨i,hi⟩ := c _ p
  obtain ⟨ip,it⟩ := Finset.mem_inter.mp hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at ip
  rcases ip with rfl|rfl|rfl
  · exact (Finset.mem_sdiff.mp hx).2 it
  · exact (Finset.mem_sdiff.mp hy).2 it
  · exact (Finset.mem_sdiff.mp hz).2 it

theorem cover_of_sidon (s : IsSidon (S : Set ℝ)) :
    IsTransversal (apEdges F) (F \ S) := by
  intro e he
  obtain ⟨x,y,z,hx,hy,hz,xy,yz,e,rfl⟩ := mem_apEdges.mp he
  by_contra p
  have sub : ({x,y,z} : Finset ℝ) ⊆ S := by
    intro i hi
    by_contra n
    have : i ∈ F := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> assumption
    exact p ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨this,n⟩⟩⟩
  rw [two_mul] at e
  have r := s x (sub (by simp)) y (sub (by simp)) z (sub (by simp)) y (sub (by simp)) e
  exact xy.ne (r.elim And.left And.left)

/-- A maximum Sidon subset, with the exact transversal complement formula. -/
theorem complement (h : Is45 (F : Set ℝ)) :
    ∃ S ⊆ F, IsSidon (S : Set ℝ) ∧ S.card + τ (apEdges F) = F.card ∧
      ∀ U ⊆ F, IsSidon (U : Set ℝ) → U.card ≤ S.card := by
  obtain ⟨T,t⟩ := (ap_inQ h).clean.opt
  have sub := t.sub.trans supp_subset
  have n := Finset.card_sdiff_add_card_eq_card sub
  rw [t.2] at n
  refine ⟨F \ T,Finset.sdiff_subset,sidon_of_cover h t.1,n,?_⟩
  intro U us s
  have := tau_le (cover_of_sidon (F := F) s)
  have := Finset.card_sdiff_add_card_eq_card us
  omega

/-- Lower bound for fixed progression graphs disconnected by deleting at most
three vertices, including graphs disconnected already. -/
theorem cut_sidon (h : Is45 (F : Set ℝ)) (big : 14 < F.card)
    (c : Descent.Transfer.Cut (apEdges F) F X Y) :
    ∃ S ⊆ F, IsSidon (S : Set ℝ) ∧ (5 * F.card + 11) / 9 ≤ S.card := by
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  let _ : Descent.Forward.Laws :=
    ⟨fun {_} q => Liu757.transversal_bound q,Liu757.propositionFour⟩
  have l := Descent.Transfer.cut_bound (ap_inQ h) supp_subset big c
  obtain ⟨S,m,s,e,_⟩ := complement h
  exact ⟨S,m,s,by omega⟩

end Progression757
#print axioms Progression757.ap_inQ
#print axioms Progression757.complement
#print axioms Progression757.cut_sidon
