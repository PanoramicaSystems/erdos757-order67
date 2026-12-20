import Return

/-! The reduction for a least host. The only parameters in this file are
the two Liu inputs. Completion.lean instantiates them with the pinned proofs. -/
namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}
variable [laws : Laws]
include laws

lemma Pattern.nextDegree (p : Pattern R u v a b c d) (least : LeastHost H)
    (ord : (verts H).card = (verts R).card + 7) (he : e ∈ R) (ue : u ∈ e)
    (xe : x ∈ e) (xu : x ≠ u) : deg R x = 2 := by
  obtain ⟨y,uy,xy,rfl⟩ := third p.h.q he ue xe xu.symm
  have bud' : Bud R u x y := ⟨p.leaf,he,xu.symm,uy,xy⟩
  obtain ⟨s,st⟩ := p.stage bud'
  rcases st.alternatives with deg'|⟨dx,rfl,gap,t,g,b'⟩
  · rw [bud'.degrees,deg']
    simp
  exact ((st.strip dx gap b').impossible least ord).elim

lemma Pattern.ready (p : Pattern R u v a b c d) (least : LeastHost H)
    (ord : (verts H).card = (verts R).card + 7) : Ready R u v a b c d := by
  refine ⟨p.h.q,p.gap,p.h.eq,by have := p.largeOrder; omega,p.distinct,p.leaves,?_,
    p.avoid,p.obstruction⟩
  intro l hl e he le x xe xl
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl
  · exact p.nextDegree least ord he le xe xl
  exact p.flip.nextDegree least ord he le xe xl

theorem reduction : EarlierReduction := by
  intro H least
  obtain ⟨R,u,v,a,b,c,d,ord,p⟩ := residual_exists least.1
  exact ⟨R,u,v,a,b,c,d,ord,p.ready least ord⟩

end Descent.Forward

#print axioms Descent.Forward.reduction

