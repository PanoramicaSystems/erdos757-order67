import Ten

/-!
## The pencil at order fourteen

Avoid a search over small cores. Deleting the shared set from B
leaves at most seven points and hence cover number at most two. The
shared set cannot pay every A-edge. An A-edge missing it must be the rim.
-/

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1400000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f P Q : Pts} {s r a b c d x y z w : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

namespace Factored
variable (o : Factored H A B x y z) [laws : Laws]
include o laws

lemma rim : ∃ f ∈ A, Disjoint f ({x,y,z} : Pts) := by
  let X : Pts := {x,y,z}
  have k := o.toTriad
  obtain ⟨n,ca,ten,cb,_⟩ := o.counts
  have sub : X ⊆ verts B := fun _ h => (k.shared _ h).2
  have c : X.card = 3 := by simp [X,k.xy,k.xz,k.yz]
  have vd := Finset.card_sdiff_add_card_eq_card sub
  have u := Finset.card_le_card (LeafProof.ground_del (Finset.Subset.refl (verts B)) X)
  have q := k.qb.mono (del_subset B X)
  have md : (del B X).card ≤ 5 := by
    rcases (del B X).eq_empty_or_nonempty with eq|ne
    · rw [eq]; decide
    have := q.gap _ (Finset.Subset.refl _) ne
    omega
  obtain ⟨T,h⟩ := q.clean.opt
  by_contra! fail
  have cov : IsTransversal H (T ∪ X) := by
    intro e he
    rw [k.eq] at he
    rcases Finset.mem_union.mp he with a|b
    · obtain ⟨i,ie,iX⟩ := Finset.not_disjoint_iff.mp (fail e a)
      exact ⟨i,Finset.mem_inter.mpr ⟨ie,Finset.mem_union_right _ iX⟩⟩
    exact h.1.of_del _ b
  have := Laws.bound q
  have := k.tight.eq
  have := k.mc
  have := h.2
  have := (tau_le cov).trans (Finset.card_union_le ..)
  omega

lemma spoke {h : ℕ} (hf : f ∈ A) (xf : x ∉ f)
    (all : ∀ i ∈ verts A, i = x ∨ i = y ∨ i = z ∨ i = h ∨ i ∈ f) :
    ∃ j ∈ f, ({h,j,x} : Pts) ∈ A := by
  have k := o.toTriad
  obtain ⟨e,he,xe⟩ := mem_verts.mp k.ax
  obtain ⟨a,b,xa,xb,ab,rfl⟩ := residualPair k.qa he xe
  have on (i : ℕ) (ie : i ∈ ({x,a,b} : Pts)) (ne : x ≠ i) : i = h ∨ i ∈ f := by
    rcases all i (subset_verts he ie) with rfl|rfl|rfl|m
    · exact (ne rfl).elim
    · exact (o.apart _ he xe ie).elim
    · exact (o.flip.apart _ he xe ie).elim
    exact m
  have u := on a (by simp) xa
  have v := on b (by simp) xb
  rcases u with rfl|af <;> rcases v with j|bf
  · exact (ab j.symm).elim
  · exact ⟨b,bf,by rwa [show ({a,b,x} : Pts) = {x,a,b} by ext; simp; tauto]⟩
  · subst h
    exact ⟨a,af,by rwa [show ({b,a,x} : Pts) = {x,a,b} by ext; simp; tauto]⟩
  have eq := linearTwo k.qa he hf ab (by simp) (by simp) af bf
  exact (xf (eq ▸ xe)).elim

lemma shape : ∃ h i j l, [h,i,j,l,x,y,z].Nodup ∧
    A = pencil h i j l x y z ∧ Disjoint ({h,i,j,l} : Pts) (verts B) := by
  have k := o.toTriad
  obtain ⟨f,hf,d⟩ := o.rim
  let X : Pts := {x,y,z}
  have df : Disjoint f X := d
  have sub : f ∪ X ⊆ verts A := Finset.union_subset (subset_verts hf) fun _ h => (k.shared _ h).1
  have c : X.card = 3 := by simp [X,k.xy,k.xz,k.yz]
  have ct := Finset.card_sdiff_add_card_eq_card sub
  rw [Finset.card_union_of_disjoint df,k.qa.l3.card3 _ hf,c,o.seven] at ct
  obtain ⟨h,he⟩ := Finset.card_eq_one.mp (show (verts A \ (f ∪ X)).card = 1 by omega)
  have hh := Finset.mem_sdiff.mp (show h ∈ verts A \ (f ∪ X) by rw [he]; simp)
  have nf : h ∉ f := fun m => hh.2 (Finset.mem_union_left _ m)
  have nx : h ∉ X := fun m => hh.2 (Finset.mem_union_right _ m)
  have all (u : ℕ) (a : u ∈ verts A) : u = x ∨ u = y ∨ u = z ∨ u = h ∨ u ∈ f := by
    by_cases m : u ∈ f ∪ X
    · simp only [X,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      tauto
    have e := Finset.mem_sdiff.mpr ⟨a,m⟩
    rw [he,Finset.mem_singleton] at e
    tauto
  obtain ⟨i,fi,a⟩ := o.spoke hf (fun t => Finset.disjoint_left.mp d t (by simp)) all
  obtain ⟨j,fj,b⟩ := o.rot.spoke (h := h) hf (fun t => Finset.disjoint_left.mp d t (by simp))
    (fun u m => by have := all u m; tauto)
  obtain ⟨l,fl,c'⟩ := o.rot.rot.spoke (h := h) hf (fun t => Finset.disjoint_left.mp d t (by simp))
    (fun u m => by have := all u m; tauto)
  have hi : h ≠ i := fun e => nf (e.symm ▸ fi)
  have hj : h ≠ j := fun e => nf (e.symm ▸ fj)
  have hl : h ≠ l := fun e => nf (e.symm ▸ fl)
  have ij : i ≠ j := by
    rintro rfl
    have u := linearTwo k.qa a b hi (by simp) (by simp) (by simp) (by simp)
    exact o.apart _ a (by simp) (by rw [u]; simp)
  have il : i ≠ l := by
    rintro rfl
    have u := linearTwo k.qa a c' hi (by simp) (by simp) (by simp) (by simp)
    exact o.flip.apart _ a (by simp) (by rw [u]; simp)
  have jl : j ≠ l := by
    rintro rfl
    have u := linearTwo k.qa b c' hj (by simp) (by simp) (by simp) (by simp)
    exact o.rot.apart _ b (by simp) (by rw [u]; simp)
  have eq : ({i,j,l} : Pts) = f := Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff,fi,fj,fl]) (by rw [k.qa.l3.card3 _ hf]; simp [ij,il,jl])
  have nd : [h,i,j,l,x,y,z].Nodup := by
    have ni := Finset.disjoint_left.mp df fi
    have nj := Finset.disjoint_left.mp df fj
    have nl := Finset.disjoint_left.mp df fl
    simp [X,List.nodup_cons,hi,hj,hl,ij,il,jl,k.xy,k.xz,k.yz] at ni nj nl nx ⊢
    tauto
  refine ⟨h,i,j,l,nd,?_,?_⟩
  · apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · simp only [pencil,Finset.insert_subset_iff,Finset.singleton_subset_iff,eq]
      exact ⟨hf,a,b,c'⟩
    rw [Attach.pencil_card nd,o.counts.2.1]
  rw [show ({h,i,j,l} : Pts) = insert h f by rw [← eq]]
  apply Finset.disjoint_left.mpr
  have sharing : verts A ∩ verts B = X := k.inter
  intro u um ub
  rcases Finset.mem_insert.mp um with rfl|uf
  · exact nx (sharing ▸ Finset.mem_inter.mpr ⟨hh.1,ub⟩)
  exact Finset.disjoint_left.mp df uf (sharing ▸ Finset.mem_inter.mpr ⟨subset_verts hf uf,ub⟩)

end Factored
end Descent.Forward
