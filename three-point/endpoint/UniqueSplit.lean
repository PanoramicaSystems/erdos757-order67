import Classification
import OnlyRim

/-! Uniqueness of the unordered partition of any marked example. -/
namespace Review757
open Descent OpenProblemsLab.HY Liu757
variable {E A B C D : Fam}

lemma Marked.complement (m : Marked E A B) : E \ A = B := by
  ext e
  rw [m.eq,Finset.mem_sdiff,Finset.mem_union]
  exact ⟨fun h => h.1.resolve_left h.2,fun b => ⟨Or.inr b,fun a => Finset.disjoint_left.mp m.dis a b⟩⟩

namespace S1
variable {f : ℕ → ℕ}

lemma canonical (inj : Set.InjOn f (↑V : Set ℕ))
    (m : Marked (send f H) A B) (s : SideSize A B) :
    A = send f left.toFinset ∧ B = send f right.toFinset := by
  let U := H.filter (fun e => e.image f ∈ A)
  have sub : U ⊆ H := Finset.filter_subset ..
  have ae : send f U = A := by
    ext d
    constructor
    · intro u
      obtain ⟨e,p,rfl⟩ := Finset.mem_image.mp u
      exact (Finset.mem_filter.mp p).2
    intro a
    obtain ⟨e,p,rfl⟩ := Finset.mem_image.mp (m.sub a)
    exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨p,a⟩,rfl⟩
  have be : send f (H \ U) = B := by
    rw [← m.complement]
    ext d
    constructor
    · intro b
      obtain ⟨e,p,rfl⟩ := Finset.mem_image.mp b
      obtain ⟨h,n⟩ := Finset.mem_sdiff.mp p
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ h,fun k => n (Finset.mem_filter.mpr ⟨h,k⟩)⟩
    intro b
    obtain ⟨h,n⟩ := Finset.mem_sdiff.mp b
    obtain ⟨e,p,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨e,Finset.mem_sdiff.mpr ⟨p,fun u => n (Finset.mem_filter.mp u).2⟩,rfl⟩
  obtain ⟨c,u,v⟩ := s
  rw [← ae,edge_card inj sub] at c
  rw [← ae,support_card inj sub] at u
  rw [← be,support_card inj Finset.sdiff_subset] at v
  have eq := only_rim U (Finset.mem_powersetCard.mpr ⟨sub,c⟩) u v
  rw [eq] at ae be
  rw [natural.complement] at be
  exact ⟨ae.symm,be.symm⟩
end S1

theorem unique_split (q : InQ E) (j : Joined E)
    (h : 3 * (verts E).card + E.card = 9 * τ E)
    (m : Marked E A B) (n : Marked E C D) :
    A = C ∧ B = D ∨ A = D ∧ B = C := by
  obtain ⟨⟨f,inj,rfl⟩,a⟩ := m.orientation q j h
  have b := (n.orientation q j h).2
  rcases a with a|a
  · obtain ⟨u,v⟩ := S1.canonical inj m a
    rcases b with b|b
    · obtain ⟨w,t⟩ := S1.canonical inj n b
      exact Or.inl ⟨u.trans w.symm,v.trans t.symm⟩
    obtain ⟨w,t⟩ := S1.canonical inj n.swap b
    exact Or.inr ⟨u.trans w.symm,v.trans t.symm⟩
  obtain ⟨u,v⟩ := S1.canonical inj m.swap a
  rcases b with b|b
  · obtain ⟨w,t⟩ := S1.canonical inj n b
    exact Or.inr ⟨v.trans t.symm,u.trans w.symm⟩
  obtain ⟨w,t⟩ := S1.canonical inj n.swap b
  exact Or.inl ⟨v.trans t.symm,u.trans w.symm⟩

end Review757
#print axioms Review757.unique_split
