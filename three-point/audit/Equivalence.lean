import Wording
import Statement

/-!
## Check the interpretation before using the new result

Both directions are obtained by transporting the witnesses. Neither
direction needs the exclusion theorem or the completed reduction.
-/

namespace Wording757

open OpenProblemsLab.HY

variable {H : Family} {k : ℕ} {T : Points}

theorem support_eq : support H = verts H := rfl

theorem class_iff : (triples H ∧ noSeven H ∧ noEight H) ↔ Liu757.InQ H := by
  constructor
  · rintro ⟨⟨t,l,g⟩,s,e⟩
    exact ⟨⟨t,l⟩,s,e,g⟩
  intro q
  exact ⟨⟨q.l3.card3,q.l3.linear,q.gap⟩,q.f7,q.q8⟩

theorem connected_iff : connected H ↔ Liu757.Joined H := by
  constructor
  · intro c A sub ae be dis
    have d : Disjoint A (H \ A) := Finset.disjoint_left.mpr
      (fun _ h m => (Finset.mem_sdiff.mp m).2 h)
    obtain ⟨i,a,b⟩ := c A (H \ A) (Finset.union_sdiff_of_subset sub).symm d ae be
    exact Finset.disjoint_left.mp dis a b
  intro j A B eq dis ae be
  have sub : A ⊆ H := by rw [eq]; exact Finset.subset_union_left
  have r : H \ A = B := by
    rw [eq]
    ext e
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,
      fun m => Finset.disjoint_left.mp dis m h⟩⟩
  have j' := j A sub ae (r.symm ▸ be)
  rw [r] at j'
  by_contra p
  exact j' (Finset.disjoint_left.mpr (fun i a b => p ⟨i,a,b⟩))

theorem hits_iff : hits H T ↔ IsTransversal H T := by
  constructor
  · intro c e he
    obtain ⟨x,m,t⟩ := c e he
    exact ⟨x,Finset.mem_inter.mpr ⟨m,t⟩⟩
  intro c e he
  obtain ⟨x,m⟩ := c e he
  exact ⟨x,Finset.mem_inter.mp m⟩

theorem cost_iff (q : Liu757.InQ H) : leastCover H k ↔ k = Liu757.τ H := by
  obtain ⟨U,m⟩ := q.clean.opt
  constructor
  · rintro ⟨⟨T,_,t,rfl⟩,lo⟩
    exact le_antisymm ((lo U m.sub (hits_iff.mpr m.1)).trans_eq m.2)
      (Liu757.tau_le (hits_iff.mp t))
  rintro rfl
  exact ⟨⟨U,m.sub,hits_iff.mpr m.1,m.2⟩,
    fun _ _ h => Liu757.tau_le (hits_iff.mp h)⟩

theorem translate : forbidden H ↔ Descent.Separator H := by
  constructor
  · rintro ⟨t,a,b,c,n,⟨k,h,e⟩,p⟩
    have q := class_iff.mp ⟨t,a,b⟩
    rw [(cost_iff q).mp h] at e
    exact ⟨q,connected_iff.mp c,n,e,p⟩
  rintro ⟨q,j,n,e,p⟩
  obtain ⟨t,a,b⟩ := class_iff.mpr q
  exact ⟨t,a,b,connected_iff.mpr j,n,⟨_,(cost_iff q).mpr rfl,e⟩,p⟩

end Wording757
#print axioms Wording757.translate
