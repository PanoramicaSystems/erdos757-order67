import Adjoin
import PortTable

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

/-- The only excluded points on a slack-six ground. -/
structure Lock (E : Fam) (V : Pts) (x y : ℕ) : Prop where
  h : State E V 6
  hx : x ∈ V
  hy : y ∈ V
  ne : x ≠ y
  fx : Forced E x
  fy : Forced E y

structure Locked (E : Fam) (V : Pts) (x y : ℕ) (t : Fin 3) (g : Fin 9 → ℕ) : Prop
    extends Lock E V x y, Whole E t g where
  ox : x ∉ Block.inside g
  oy : y ∉ Block.inside g

variable [laws : Laws]
include laws

lemma Lock.other (p : Lock E V x y) (hz : z ∈ V) (xz : x ≠ z) (yz : y ≠ z) :
    Available E z := p.h.other p.hx p.hy p.ne p.fx p.fy hz xz yz

lemma Lock.identify (p : Lock E V x y) (hz : z ∈ V) (f : Forced E z) : z = x ∨ z = y := by
  by_contra! u
  exact f (p.other hz u.1.symm u.2.symm)

lemma Lock.openBlock (p : Lock E V x y) (gap : E.card + 3 ≤ V.card)
    (conn : ∀ a ∉ V, Joined (insert {a,x,y} E)) : ∃ t g, Locked E V x y t g := by
  obtain ⟨t,g,b,u,v⟩ := p.h.paired p.hx p.hy p.ne p.fx p.fy gap conn
  exact ⟨_,_,p,b,u,v⟩

namespace Locked
variable (p : Locked E V x y t g)
include p

lemma rest : Lock (del E (Block.inside g)) (V \ Block.inside g) x y :=
  ⟨(p.toWhole.strip p.h (by decide)).1,Finset.mem_sdiff.mpr ⟨p.hx,p.ox⟩,
    Finset.mem_sdiff.mpr ⟨p.hy,p.oy⟩,p.ne,p.toWhole.inheritForced p.h (by decide) p.fx,
    p.toWhole.inheritForced p.h (by decide) p.fy⟩

lemma drop : τ (del E (Block.inside g)) + 3 = τ E :=
  (p.toWhole.strip p.h (by decide)).2.1

lemma mix (hz : z ∈ Block.inside g) (av : Available (del E (Block.inside g)) w) :
    Compatible E z w := by
  obtain ⟨T,u,h⟩ := av
  obtain ⟨S,s,c,v⟩ := p.toWhole.rem.prescribe z hz
  have := p.drop
  have := u.2
  exact ⟨_,opt (p.toWhole.recombine u.1 v) ((Finset.card_union_le ..).trans (by omega)),
    Finset.mem_union_right _ s,Finset.mem_union_left _ h⟩

lemma bothIn (hz : z ∈ Block.inside g) (hw : w ∈ Block.inside g)
    (av : Available (del E (Block.inside g)) (g 1) ∧ Available (del E (Block.inside g)) (g 2)) :
    Compatible E z w := by
  obtain ⟨a,ha,S,c,hz',hw',v⟩ := onePort (t := t) hz hw
  have h : Available (del E (Block.inside g)) a := ha.elim
    (fun e => e.symm ▸ av.1) (fun e => e.symm ▸ av.2)
  obtain ⟨T,u,at'⟩ := h
  have := p.drop
  have := u.2
  have b : T ∪ insert a S = T ∪ S := by ext; simp; grind
  have cov := p.toWhole.recombine u.1 v
  rw [b] at cov
  exact ⟨_,opt cov ((Finset.card_union_le ..).trans (by omega)),Finset.mem_union_right _ hz',
    Finset.mem_union_right _ hw'⟩

/-- If just one port is available, adding the other and completing the
base with two points realizes that excluded port in a minimum. -/
lemma dichotomy :
    (Available (del E (Block.inside g)) (g 1) ∧ Available (del E (Block.inside g)) (g 2)) ∨
      (∀ i ∈ verts (Block.edges g t), i ∉ Block.inside g → i = x ∨ i = y) := by
  let R := del E (Block.inside g)
  obtain ⟨a,b,c,d,_⟩ := p.toWhole.ends
  have a' := Finset.mem_sdiff.mpr ⟨p.h.sub a,c⟩
  have b' := Finset.mem_sdiff.mpr ⟨p.h.sub b,d⟩
  have bad (i : ℕ) (hi : i ∈ V \ Block.inside g) (bi : Forced R i) : Forced E i := by
    rcases p.rest.identify hi bi with rfl|rfl
    · exact p.fx
    · exact p.fy
  have conflict (i j : ℕ) (f : Forced E i) (v : Available R j)
      (u : g 1 = i ∨ g 1 = j) (w : g 2 = i ∨ g 2 = j) : False := by
    obtain ⟨T,h,jt⟩ := v
    have l : g 1 ∈ insert i T := by rw [Finset.mem_insert]; grind
    have r : g 2 ∈ insert i T := by rw [Finset.mem_insert]; grind
    obtain ⟨U,cU,sub,cov⟩ := bothPorts (t := t) l r
    have m := more h.1 ((Finset.subset_insert ..).trans sub)
    have z := p.toWhole.recombine m cov
    rw [Finset.union_self] at z
    have := Finset.card_insert_le i T
    have := h.2
    have := p.drop
    unfold R at *
    exact f ⟨_,opt z (by omega),sub (Finset.mem_insert_self ..)⟩
  by_cases l : Available R (g 1)
  · by_cases r : Available R (g 2)
    · exact Or.inl ⟨l,r⟩
    exact (conflict _ _ (bad _ b' r) l (Or.inr rfl) (Or.inl rfl)).elim
  right
  have r : Forced R (g 2) := fun h => conflict _ _ (bad _ a' l) h (Or.inl rfl) (Or.inr rfl)
  intro i hi ni
  rcases Whole.exterior hi ni with rfl|rfl
  · exact p.rest.identify a' l
  exact p.rest.identify b' r

