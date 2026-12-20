import Ten
import BaseCross

/-! Translating the four-cycle test to the original edge family. -/

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1400000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f P Q : Pts} {s r a b c d x y z w : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

open Review757.Table

namespace Duo
variable (p : Duo B x P Q)
include p

lemma distinctPairs : Disjoint P Q := by
  apply Finset.disjoint_left.mpr
  intro i ip iq
  have ix : i ≠ x := fun e => p.np (e ▸ ip)
  have e := linearTwo p.q p.left p.swap.left ix
    (Finset.mem_insert_of_mem ip) (Finset.mem_insert_self ..)
    (Finset.mem_insert_of_mem iq) (Finset.mem_insert_self ..)
  have u := congrArg (fun s : Pts => s.erase x) e
  exact p.ne (by simpa [p.np,p.nq] using u)

lemma decode (v : (verts B).erase x = Finset.univ.image g) (no : ({x,y,z} : Pts) ∉ B)
    (ports : ({y,z} : Pts) = {g 1,g 2}) :
    ∃ i j : Fin 9, i ≠ j ∧ ({i,j} : Finset (Fin 9)) ≠ {1,2} ∧ P = {g i,g j} := by
  have u (a : ℕ) (ap : a ∈ P) : ∃ i, g i = a := by
    have va : a ∈ (verts B).erase x :=
      Finset.mem_erase.mpr ⟨fun h => p.np (h ▸ ap),subset_verts p.left (Finset.mem_insert_of_mem ap)⟩
    rw [v] at va
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp va
    exact ⟨i,rfl⟩
  obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp p.size
  obtain ⟨i,rfl⟩ := u a (by rw [eq]; simp)
  obtain ⟨j,rfl⟩ := u b (by rw [eq]; simp)
  refine ⟨i,j,fun e => ne (congrArg g e),?_,eq⟩
  intro hij
  have h := congrArg (Finset.image g) hij
  simp only [Finset.image_insert,Finset.image_singleton] at h
  apply no
  have m := p.left
  rwa [eq,h,← ports] at m

lemma unionEq : B = insert (insert x P) (insert (insert x Q) (del B {x})) := by
  ext e
  simp only [Finset.mem_insert,memD]
  constructor
  · intro m
    by_cases n : x ∈ e
    · exact (p.casesOnEdge m n).imp_right Or.inl
    exact Or.inr (Or.inr ⟨m,n⟩)
  rintro (rfl|rfl|h)
  · exact p.left
  · exact p.swap.left
  exact h.1

end Duo

lemma Factored.cross [laws : Laws] (o : Factored H A B x y z) (p : Duo B x P Q)
    (d : del B {x} = Block.edges g t) (ports : ({y,z} : Pts) = {g 1,g 2})
    {i j : Fin 9} (ip : g i ∈ P) (jq : g j ∈ Q) : j ∈ neighbors t i := by
  have ne : i ≠ j := by
    rintro rfl
    exact Finset.disjoint_left.mp p.distinctPairs ip jq
  by_contra v
  obtain ⟨S,m,h,k⟩ := obstruction t i j ne v
  obtain ⟨c,cover⟩ := payments t S m
  have cv : IsTransversal (del B {x}) (S.image g) := by
    rw [d]
    intro e he
    obtain ⟨e,et,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a,ha⟩ := cover e et
    obtain ⟨u,w⟩ := Finset.mem_inter.mp ha
    exact ⟨g a,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem g u,Finset.mem_image_of_mem g w⟩⟩
  have cb := p.finish cv (hit ip (Finset.mem_image_of_mem g h)) (hit jq (Finset.mem_image_of_mem g k))
  have := tau_le cb
  have := o.counts.2.2.2.2
  have l : (S.image g).card ≤ S.card := Finset.card_image_le
  rcases c with c|⟨c,s1,s2⟩
  · omega
  have u : ({y,z} : Pts) ⊆ S.image g := by
    rw [ports]
    exact Finset.insert_subset_iff.mpr ⟨Finset.mem_image_of_mem g s1,
      Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem g s2)⟩
  exact o.rot.incompat ⟨_,opt cb (by omega),u (by simp),u (by simp)⟩

lemma permEdges (g : Fin 9 → ℕ) : Block.edges (g ∘ perm) 1 = Block.edges g 1 := by
  have e := congrArg (Finset.image (Finset.image g)) autoRow
  simp only [Finset.image_image] at e
  exact e

lemma Factored.model [laws : Laws] (o : Factored H A B x y z) (dx : deg B x = 2) :
    ∃ g : Fin 9 → ℕ, ({y,z} : Pts) = {g 1,g 2} ∧
      B = insert {x,g 1,g 6} (insert {x,g 4,g 5} (Block.edges g 1)) := by
  obtain ⟨P,Q,p⟩ := duo o.toTriad.qb dx
  obtain ⟨t,g,_,d,v,ports⟩ := o.boundary dx
  obtain ⟨i,j,ij,ni,pe⟩ := p.decode v o.noX ports
  obtain ⟨k,l,kl,nk,qe⟩ := p.swap.decode v o.noX ports
  have across {a : Fin 9} (m : g a ∈ Q) : a ∈ neighbors t i ∩ neighbors t j :=
    Finset.mem_inter.mpr ⟨o.cross p d ports (by rw [pe]; simp) m,o.cross p d ports (by rw [pe]; simp) m⟩
  obtain ⟨rfl,u,hu,alts⟩ := square t i j ij ni k (across (by rw [qe]; simp))
    l (across (by rw [qe]; simp)) kl nk
  have mapPairs {a b c e : Fin 9} (m : ({a,b} : Finset (Fin 9)) = {c,e}) :
      ({g a,g b} : Pts) = {g c,g e} := by
    simpa only [Finset.image_insert,Finset.image_singleton] using congrArg (Finset.image g) m
  have raw : B = insert {x,g u,g 6} (insert {x,g 4,g 5} (Block.edges g 1)) := by
    rcases alts with ⟨a,b⟩|⟨a,b⟩
    · have h := p.unionEq
      rwa [pe,qe,mapPairs a,mapPairs b,d] at h
    have h := p.swap.unionEq
    rwa [pe,qe,mapPairs a,mapPairs b,d] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact ⟨g,ports,raw⟩
  refine ⟨g ∘ perm,?_,?_⟩
  · rw [ports]
    change ({g 1,g 2} : Pts) = {g 2,g 1}
    ext; simp; tauto
  rw [permEdges]
  change B = insert {x,g 2,g 6} (insert {x,g 5,g 4} (Block.edges g 1))
  rw [show ({x,g 5,g 4} : Pts) = {x,g 4,g 5} by ext; simp; tauto]
  exact raw

end Descent.Forward
