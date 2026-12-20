import Shadow
import UniqueSplit

/-!
## The exact vertex connectivity of the fixed shadow graph

The nonempty hypothesis excludes only the empty edge family. The
definition of a cut preserves the adjacency of surviving vertices even
when the third member of their triple is deleted.
-/
namespace Review757
open Descent Descent.Forward Descent.Shadow OpenProblemsLab.HY Liu757
variable {E A B : Fam} {X Y U V : Pts}

/-- Minimum cardinality of the complement of two nonempty separated sides. -/
def Connectivity (E : Fam) (k : ℕ) : Prop :=
  (∀ X Y, Sides E (verts E) X Y → k ≤ (verts E \ (X ∪ Y)).card) ∧
  ∃ X Y, Sides E (verts E) X Y ∧ (verts E \ (X ∪ Y)).card = k

lemma Marked.nonempty (m : Marked E A B) (q : InQ E) : (verts A \ verts B).Nonempty := by
  have n : A.Nonempty := Finset.card_pos.mp (by have := m.ca; omega)
  have l := q.gap A m.sub n
  by_contra t
  have s : verts A ⊆ verts B := by
    intro i h
    by_contra i'
    exact t ⟨i,Finset.mem_sdiff.mpr ⟨h,i'⟩⟩
  have := m.ca
  have cut := m.cut
  rw [Finset.inter_eq_left.mpr s] at cut
  omega

lemma Marked.cutThree (m : Marked E A B) (q : InQ E) :
    ∃ X Y, Sides E (verts E) X Y ∧ (verts E \ (X ∪ Y)).card = 3 := by
  refine ⟨verts A \ verts B,verts B \ verts A,⟨Finset.sdiff_subset.trans (verts_mono m.sub),
    Finset.sdiff_subset.trans (verts_mono m.swap.sub),m.nonempty q,m.swap.nonempty q,?_,?_⟩,?_⟩
  · exact Finset.disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp a).2 (Finset.mem_sdiff.mp b).1
  · intro e he
    rw [m.eq] at he
    rcases Finset.mem_union.mp he with a|b
    · exact Or.inr (Finset.disjoint_left.mpr fun _ i s => (Finset.mem_sdiff.mp s).2 (subset_verts a i))
    exact Or.inl (Finset.disjoint_left.mpr fun _ i s => (Finset.mem_sdiff.mp s).2 (subset_verts b i))
  have e : verts E \ ((verts A \ verts B) ∪ (verts B \ verts A)) = verts A ∩ verts B := by
    rw [m.eq,verts_union]
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
    tauto
  rw [e,m.cut]

private theorem inputs : Laws := ⟨fun {_} l => Liu757.transversal_bound l,Liu757.propositionFour⟩

lemma smallCut (q : InQ E) (j : Joined E) (h : 3 * (verts E).card + E.card = 9 * τ E)
    (s : Sides E (verts E) X Y) (u : (verts E \ (X ∪ Y)).card ≤ 3) :
    ∃ A B, Marked E A B ∧ verts E \ (X ∪ Y) = verts A ∩ verts B := by
  let _ := inputs
  have be : State E (verts E) 0 := ⟨q,Finset.Subset.refl _,by omega⟩
  obtain ⟨A,B,eq,d,a,b,l,sub⟩ := Shadow.partition be j s
  have := Finset.card_le_card sub
  exact ⟨A,B,⟨eq,d,a,b,by omega⟩,(Finset.eq_of_subset_of_card_le sub (by omega)).symm⟩

theorem unique_cut (q : InQ E) (j : Joined E) (h : 3 * (verts E).card + E.card = 9 * τ E)
    (s : Sides E (verts E) X Y) (u : (verts E \ (X ∪ Y)).card ≤ 3)
    (r : Sides E (verts E) U V) (v : (verts E \ (U ∪ V)).card ≤ 3) :
    verts E \ (X ∪ Y) = verts E \ (U ∪ V) := by
  obtain ⟨A,B,m,c⟩ := smallCut q j h s u
  obtain ⟨C,D,n,d⟩ := smallCut q j h r v
  rw [c,d]
  rcases unique_split q j h m n with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact Finset.inter_comm ..

theorem connectivity (q : InQ E) (j : Joined E) (ne : E.Nonempty)
    (h : 3 * (verts E).card + E.card = 9 * τ E) :
    (S1.IsS1 E ∧ Connectivity E 3) ∨ (¬ S1.IsS1 E ∧ Connectivity E 4) := by
  let _ := inputs
  have be : State E (verts E) 0 := ⟨q,Finset.Subset.refl _,by omega⟩
  by_cases i : S1.IsS1 E
  · obtain ⟨A,B,a,d,b,c,u⟩ := (classify q j h).mpr i
    have m : Marked E A B := ⟨a,d,b,c,u⟩
    refine Or.inl ⟨i,?_,m.cutThree q⟩
    intro X Y s
    obtain ⟨_,_,_,_,_,_,l,sub⟩ := Shadow.partition be j s
    exact l.trans (Finset.card_le_card sub)
  have lo : ∀ X Y, Sides E (verts E) X Y → 4 ≤ (verts E \ (X ∪ Y)).card := by
    intro X Y s
    by_contra! u
    obtain ⟨_,_,m,_⟩ := smallCut q j h s (by omega)
    exact i (m.orientation q j h).1
  obtain ⟨X,Y,s,u⟩ := Shadow.upper be j ne
  exact Or.inr ⟨i,lo,X,Y,s,le_antisymm u (lo _ _ s)⟩

end Review757
#print axioms Review757.connectivity
#print axioms Review757.unique_cut
