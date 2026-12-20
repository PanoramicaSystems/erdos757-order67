import Buds

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}

structure Ban (R : Fam) (u v : ℕ) : Prop where
  hu : u ∈ verts R
  hv : v ∈ verts R
  ne : u ≠ v
  ap : Apart R u v
  fu : Forced R u
  fv : Forced R v

def Obstruct (R : Fam) (u v a b c d : ℕ) : Prop :=
  ∀ T : Pts, IsTransversal R T → (u ∈ T ∨ v ∈ T) → (a ∈ T ∨ b ∈ T) →
    (c ∈ T ∨ d ∈ T) → τ R + 2 ≤ T.card

structure Pattern (R : Fam) (u v a b c d : ℕ) : Prop where
  h : State R (verts R) 8
  gap : (verts R).card = R.card + 2
  large : 7 < (verts R).card
  one : Ban R u v
  two : Ban R a b
  three : Ban R c d
  obs : Obstruct R u v a b c d

lemma Ban.swap (p : Ban R u v) : Ban R v u :=
  ⟨p.hv,p.hu,p.ne.symm,fun e h x y => p.ap e h y x,p.fv,p.fu⟩

namespace Pattern
variable (p : Pattern R u v a b c d)
include p
lemma flip : Pattern R v u a b c d :=
  ⟨p.h,p.gap,p.large,p.one.swap,p.two,p.three,fun T h i => p.obs T h i.symm⟩
lemma flip2 : Pattern R u v b a c d :=
  ⟨p.h,p.gap,p.large,p.one,p.two.swap,p.three,fun T h i j => p.obs T h i j.symm⟩
lemma rot : Pattern R a b c d u v :=
  ⟨p.h,p.gap,p.large,p.two,p.three,p.one,fun T h i j k => p.obs T h k i j⟩
lemma perm : Pattern R u v c d a b :=
  ⟨p.h,p.gap,p.large,p.one,p.three,p.two,fun T h i j k => p.obs T h i k j⟩
lemma size : 16 ≤ (verts R).card := by
  have := p.h.eq
  have := p.gap
  have := p.large
  omega

lemma supported : ({u,v,a,b,c,d} : Pts) ⊆ verts R := by
  simp [Finset.insert_subset_iff,p.one.hu,p.one.hv,p.two.hu,p.two.hv,p.three.hu,p.three.hv]

lemma forced : ∀ i ∈ ({u,v,a,b,c,d} : Pts), Forced R i := by
  intro i h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p.one.fu
  · exact p.one.fv
  · exact p.two.fu
  · exact p.two.fv
  · exact p.three.fu
  · exact p.three.fv

lemma avoid (T : Pts) (h : Minimum R T) : Disjoint T {u,v,a,b,c,d} :=
  Finset.disjoint_left.mpr fun _ a' b' => p.forced _ b' ⟨T,h,a'⟩

lemma obstruction (T : Pts) (t : IsTransversal R T) (e : T.card = τ R + 1)
    (i : u ∈ T ∨ v ∈ T) (j : a ∈ T ∨ b ∈ T) (k : c ∈ T ∨ d ∈ T) : False := by
  have := p.obs T t i j k
  omega

lemma cost : τ (del R {u}) = τ R := noSave p.h.q p.one.fu
lemma test (T : Pts) (t : Minimum (del R {u}) T) (i : a ∈ T ∨ b ∈ T) (j : c ∈ T ∨ d ∈ T) : False := by
  have := p.obs _ (restore t.1) (Or.inl (Finset.mem_insert_self ..))
    (i.imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem)
    (j.imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem)
  have := p.cost
  have := t.2
  have := Finset.card_insert_le u T
  omega

variable [laws : Laws]
include laws

lemma disjoint : u ≠ a := by
  rintro rfl
  obtain ⟨m,h,eq⟩ := p.h.delete p.one.hu
  have := p.cost
  have bad (i : ℕ) (hi : i = c ∨ i = d) : i ≠ u ∧ Forced (del R {u}) i := by
    have deny (T : Pts) (t : Minimum (del R {u}) T) (m : i ∈ insert u T) : False := by
      have k : c ∈ insert u T ∨ d ∈ insert u T := hi.elim
        (fun e => Or.inl (e ▸ m)) (fun e => Or.inr (e ▸ m))
      have := p.obs _ (restore t.1) (Or.inl (Finset.mem_insert_self ..))
        (Or.inl (Finset.mem_insert_self ..)) k
      have := t.2
      have := Finset.card_insert_le u T
      omega
    constructor
    · rintro rfl
      obtain ⟨T,t⟩ := h.q.clean.opt
      exact deny _ t (Finset.mem_insert_self ..)
    rintro ⟨T,t,it⟩
    exact deny _ t (Finset.mem_insert_of_mem it)
  obtain ⟨cu,fc⟩ := bad c (Or.inl rfl)
  obtain ⟨du,fd⟩ := bad d (Or.inr rfl)
  have := h.two (Finset.mem_erase.mpr ⟨cu,p.three.hu⟩) (Finset.mem_erase.mpr ⟨du,p.three.hv⟩)
    p.three.ne fc fd
  omega

lemma distinct : [u,v,a,b,c,d].Nodup := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
  have := p.one.ne
  have := p.two.ne
  have := p.three.ne
  have := p.disjoint
  have := p.flip.disjoint
  have := p.flip2.disjoint
  have := p.flip.flip2.disjoint
  have := p.perm.disjoint
  have := p.flip.perm.disjoint
  have := p.perm.flip2.disjoint
  have := p.flip.perm.flip2.disjoint
  have := p.rot.disjoint
  have := p.rot.flip.disjoint
  have := p.rot.flip2.disjoint
  have := p.rot.flip.flip2.disjoint
  grind

