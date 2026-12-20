import Boundary
import Base
import Entrypoint

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}

lemma hit3 (t : IsTransversal E T) (h : ({x,y,z} : Pts) ∈ E) :
    x ∈ T ∨ y ∈ T ∨ z ∈ T := by
  obtain ⟨u,hu⟩ := t _ h
  obtain ⟨m,ut⟩ := Finset.mem_inter.mp hu
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl|rfl|rfl <;> simp [ut]

structure Crown (V : Pts) (h k j i x y z : ℕ) : Prop where
  tips : ({x,y,z} : Pts) ⊆ V
  nd : [h,k,j,i,x,y,z].Nodup
  fresh : Disjoint ({h,k,j,i} : Pts) V

lemma crown (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : ∃ h k j i, Crown V h k j i x y z := by
  obtain ⟨h,k,j,i,p,q,r,nd,f⟩ := fresh_seven V
  have fr : Disjoint ({h,k,j,i} : Pts) V := f.mono_left (by simp [Finset.insert_subset_iff])
  have tips : ({x,y,z} : Pts) ⊆ V := by simp [Finset.insert_subset_iff,hx,hy,hz]
  have := fr.mono_right tips
  refine ⟨h,k,j,i,tips,?_,fr⟩
  simp [List.nodup_cons] at nd this ⊢
  grind

namespace Crown
variable {h k j i : ℕ} (p : Crown V h k j i x y z)
include p

lemma disj (sub : verts E ⊆ V) : Disjoint (pencil h k j i x y z) E := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  have hd := (p.fresh.mono_right sub).symm.mono_left (subset_verts he')
  simp only [pencil,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl <;> simp at hd

lemma ground (sub : verts E ⊆ V) :
    verts (pencil h k j i x y z ∪ E) ⊆ ({h,k,j,i} : Pts) ∪ V := by
  rw [verts_union,Attach.pencil_verts]
  intro a ha
  rcases Finset.mem_union.mp ha with u|u
  · have tips := p.tips
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at u ⊢
    have : x ∈ V := tips (by simp)
    have : y ∈ V := tips (by simp)
    have : z ∈ V := tips (by simp)
    grind
  exact Finset.mem_union_right _ (sub u)

lemma vc : (({h,k,j,i} : Pts) ∪ V).card = V.card + 4 := by
  rw [Finset.card_union_of_disjoint p.fresh,add_comm]
  have nd := p.nd
  simp [List.nodup_cons] at nd
  have hc : ({h,k,j,i} : Pts).card = 4 := by
    have u : [h,k,j,i].Nodup := by simp [List.nodup_cons]; grind
    simpa using List.toFinset_card_of_nodup u
  rw [hc]

lemma mc (sub : verts E ⊆ V) : (pencil h k j i x y z ∪ E).card = E.card + 4 := by
  rw [Finset.card_union_of_disjoint (p.disj sub),Attach.pencil_card p.nd,add_comm]

lemma price (q : InQ (pencil h k j i x y z ∪ E)) (sub : verts E ⊆ V)
    (xy : ¬ Compatible E x y) (xz : ¬ Compatible E x z) (yz : ¬ Compatible E y z) :
    τ E + 2 ≤ τ (pencil h k j i x y z ∪ E) := by
  obtain ⟨T,t,ct⟩ := q.clean.opt
  have old : IsTransversal E (T ∩ V) := by
    apply more (t.mono (show E ⊆ pencil h k j i x y z ∪ E from Finset.subset_union_right)).inter_verts
    exact Finset.inter_subset_inter (Finset.Subset.refl _) sub
  have lo := tau_le old
  have sum := Finset.card_sdiff_add_card_inter T V
  have hr := hit3 t (x := k) (y := j) (z := i) (by simp [pencil])
  have h1 := hit3 t (x := h) (y := k) (z := x) (by simp [pencil])
  have h2 := hit3 t (x := h) (y := j) (z := y) (by simp [pencil])
  have h3 := hit3 t (x := h) (y := i) (z := z) (by simp [pencil])
  have fresh := p.fresh
  have nd := p.nd
  have tips := p.tips
  have a : ∀ r ∈ ({h,k,j,i} : Pts), r ∈ T → r ∈ T \ V := fun r u v =>
    Finset.mem_sdiff.mpr ⟨v,Finset.disjoint_left.mp fresh u⟩
  have pos : 0 < (T \ V).card := Finset.card_pos.mpr (by
    rcases hr with u|u|u <;> exact ⟨_,a _ (by simp) u⟩)
  by_contra! small
  have uniq : ∀ ⦃a b : ℕ⦄, a ∈ T \ V → b ∈ T \ V → a = b := fun {_ _} u v => Finset.card_le_one_iff.mp (show (T \ V).card ≤ 1 by omega) u v
  have m := opt old (by omega)
  have ax : x ∈ T → x ∈ T ∩ V := fun u => Finset.mem_inter.mpr ⟨u,tips (by simp)⟩
  have ay : y ∈ T → y ∈ T ∩ V := fun u => Finset.mem_inter.mpr ⟨u,tips (by simp)⟩
  have az : z ∈ T → z ∈ T ∩ V := fun u => Finset.mem_inter.mpr ⟨u,tips (by simp)⟩
  have c1 : x ∈ T → y ∈ T → False := fun u v => xy ⟨_,m,ax u,ay v⟩
  have c2 : x ∈ T → z ∈ T → False := fun u v => xz ⟨_,m,ax u,az v⟩
  have c3 : y ∈ T → z ∈ T → False := fun u v => yz ⟨_,m,ay u,az v⟩
  have ah := a h (by simp)
  have ak := a k (by simp)
  have aj := a j (by simp)
  have ai := a i (by simp)
  simp [List.nodup_cons] at nd
  grind

end Crown

variable [laws : Laws]
include laws

lemma Oriented.gaps (o : Oriented H A B x y z) :
    (verts A).card = A.card + 3 ∧ (verts B).card = B.card + 2 := by
  have u := o.toCut
  obtain ⟨h,k,j,i,p⟩ := crown u.bx u.by' u.bz u.xy u.xz u.yz
  let P := pencil h k j i x y z
  let J := P ∪ B
  have q : InQ J := pencilQ u.qb p.nd p.fresh o.noX
  have low : τ B + 2 ≤ τ J := p.price q (Finset.Subset.refl _) o.incompat o.flip.incompat o.rot.incompat
  have sub := p.ground (E := B) (Finset.Subset.refl _)
  have v := p.vc
  have c := p.mc (E := B) (Finset.Subset.refl _)
  change J.card = _ at c
  have b := budget q sub
  have := o.right.eq
  have s : State J (({h,k,j,i} : Pts) ∪ verts B) 0 := ⟨q,sub,by omega⟩
  have r : ({k,j,i} : Pts) ∈ J := by simp [J,P,pencil]
  have jo : Joined J := by
    by_contra bad
    obtain ⟨F,f,n,nr,cl⟩ := isolate bad r
    have out : ∀ a ∈ ({k,j,i} : Pts), a ∉ verts F := fun a ha hv => nr (cl _ r a ha hv)
    have no : ∀ e ∈ P, e ∉ F := by
      intro e he hf
      simp only [P,pencil,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl
      · exact nr hf
      · exact out k (by simp) (subset_verts hf (by simp))
      · exact out j (by simp) (subset_verts hf (by simp))
      · exact out i (by simp) (subset_verts hf (by simp))
    have fb : F ⊆ B := fun _ he => (Finset.mem_union.mp (f he)).resolve_left (fun a => no _ a he)
    apply u.swap.detached fb n
    · intro m
      have a : ({h,k,x} : Pts) ∈ P := by simp [P,pencil]
      exact no _ a (cl _ (Finset.mem_union_left _ a) x (by simp) m)
    intro a ha e he ae
    exact Or.inl (cl e (Finset.mem_union_right _ he) a ae ha)
  have sj : State J (verts J) 0 := by rw [s.full (by decide)]; exact s
  have jg := sj.gapTight jo ⟨_,r⟩
  rw [s.full (by decide)] at jg
  have := u.vc
  have := u.mc
  have := u.tight.gapTight u.joined (Finset.card_pos.mp (by have := u.ca; omega))
  constructor <;> omega

