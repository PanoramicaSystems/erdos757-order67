import Locked
import Contacts

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}
variable {P Q : Pts}


structure Duo (E : Fam) (x : ℕ) (P Q : Pts) : Prop where
  q : InQ E
  eq : Inc E {x} = {insert x P,insert x Q}
  ne : P ≠ Q
  np : x ∉ P
  nq : x ∉ Q

lemma duo (q : InQ E) (d : deg E x = 2) : ∃ P Q, Duo E x P Q := by
  obtain ⟨e,f,n,eq⟩ := Finset.card_eq_two.mp ((incDeg E x).trans d)
  have u := (inc1.mp (show e ∈ Inc E {x} by rw [eq]; simp)).2
  have v := (inc1.mp (show f ∈ Inc E {x} by rw [eq]; simp)).2
  refine ⟨e.erase x,f.erase x,q,?_,?_,Finset.notMem_erase _ _,Finset.notMem_erase _ _⟩
  · rw [Finset.insert_erase u,Finset.insert_erase v,eq]
  intro h
  exact n ((Finset.insert_erase u).symm.trans ((congrArg (insert x) h).trans (Finset.insert_erase v)))

namespace Duo
variable (d' : Duo E x P Q)
include d'
lemma swap : Duo E x Q P := ⟨d'.q,d'.eq.trans (by ext; simp; tauto),d'.ne.symm,d'.nq,d'.np⟩
lemma left : insert x P ∈ E := (inc1.mp (show insert x P ∈ Inc E {x} by rw [d'.eq]; simp)).1
lemma size : P.card = 2 := by
  have h := d'.q.l3.card3 _ d'.left
  rw [Finset.card_insert_of_notMem d'.np] at h
  omega
lemma casesOnEdge (he : e ∈ E) (xe : x ∈ e) : e = insert x P ∨ e = insert x Q := by
  have h := inc1.mpr ⟨he,xe⟩
  rwa [d'.eq,Finset.mem_insert,Finset.mem_singleton] at h
lemma finish (u : IsTransversal (del E {x}) T) (l : (P ∩ T).Nonempty) (r : (Q ∩ T).Nonempty) :
    IsTransversal E T := by
  intro e he
  by_cases xe : x ∈ e
  · rcases d'.casesOnEdge he xe with rfl|rfl
    · obtain ⟨a,h⟩ := l
      exact hit (Finset.mem_insert_of_mem (Finset.mem_inter.mp h).1) (Finset.mem_inter.mp h).2
    obtain ⟨a,h⟩ := r
    exact hit (Finset.mem_insert_of_mem (Finset.mem_inter.mp h).1) (Finset.mem_inter.mp h).2
  exact u _ (memD.mpr ⟨he,xe⟩)

lemma prohibit (av : Available E x) (a : y ∈ P) (b : z ∈ Q) : ¬ Compatible (del E {x}) y z := by
  rintro ⟨T,t,ty,tz⟩
  have := tau_le (d'.finish t.1 (hit a ty) (hit b tz))
  have := t.2
  have := av.drop d'.q.clean
  omega

lemma contacts (p : Whole (del E {x}) t g) (touch : ¬ Disjoint (P ∪ Q) (Block.inside g)) :
    ∃ a b, a ≠ b ∧ Helpful g t P Q a ∧ Helpful g t P Q b := by
  have nx : x ∉ verts (Block.edges g t) := fun u =>
    Finset.disjoint_left.mp (verts_del_disjoint E {x}) (verts_mono p.sub u) (by simp)
  exact two_contacts d'.q p.inj (p.sub.trans (del_subset ..)) nx d'.left d'.swap.left
    d'.ne d'.np d'.nq touch

lemma helpfulGround (p : Whole (del E {x}) t g) (h : Helpful g t P Q a) :
    a ∈ (verts E).erase x \ Block.inside g := by
  refine Finset.mem_sdiff.mpr ⟨?_,h.2.1⟩
  rcases Finset.mem_union.mp h.1 with u|u
  · rcases Finset.mem_union.mp u with v|v
    · exact delGround (Finset.Subset.refl _) x (verts_mono p.sub v)
    exact Finset.mem_erase.mpr ⟨fun e => d'.np (e ▸ v),subset_verts d'.left (Finset.mem_insert_of_mem v)⟩
  exact Finset.mem_erase.mpr ⟨fun e => d'.nq (e ▸ u),subset_verts d'.swap.left (Finset.mem_insert_of_mem u)⟩

lemma help (p : Whole (del E {x}) t g) (h : Helpful g t P Q a)
    (t' : IsTransversal (del (del E {x}) (Block.inside g)) T) (at' : a ∈ T) :
    ∃ U, IsTransversal E U ∧ T ⊆ U ∧ U.card ≤ T.card + 3 := by
  obtain ⟨_,_,S,c,v,l,r⟩ := h
  have eq : T ∪ insert a S = T ∪ S := by ext; simp; grind
  have cov := p.recombine t' v
  rw [eq] at cov
  have sub : insert a S ⊆ T ∪ S := by
    rw [← eq]; exact Finset.subset_union_right
  exact ⟨_,d'.finish cov (l.mono (Finset.inter_subset_inter (Finset.Subset.refl _) sub))
    (r.mono (Finset.inter_subset_inter (Finset.Subset.refl _) sub)), Finset.subset_union_left,
    (Finset.card_union_le ..).trans (by omega)⟩

lemma miss (p : Whole (del E {x}) t g) (d : Disjoint (P ∪ Q) (Block.inside g)) :
    Whole E t g := by
  have s := p.sub.trans (del_subset ..)
  have nx : x ∉ Block.inside g := fun u =>
    Finset.disjoint_left.mp (verts_del_disjoint E {x}) (p.rem.used u) (by simp)
  refine ⟨p.inj,s,Finset.Subset.antisymm ?_ (Block.removable p.inj s).contact⟩
  intro e he
  obtain ⟨he,m⟩ := mem_inc.mp he
  by_cases xe : x ∈ e
  · rcases d'.casesOnEdge he xe with rfl|rfl
    · exact (m (Finset.disjoint_insert_left.mpr ⟨nx,d.mono_left Finset.subset_union_left⟩)).elim
    exact (m (Finset.disjoint_insert_left.mpr ⟨nx,d.mono_left Finset.subset_union_right⟩)).elim
  rw [← p.eq]
  exact mem_inc.mpr ⟨memD.mpr ⟨he,xe⟩,m⟩

