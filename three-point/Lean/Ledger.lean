import Frame
import Attach
import Leaf

/-! Cover accounting on a specified ground, including isolated labels. -/
namespace Descent
open Liu757 OpenProblemsLab.HY
namespace Forward

class Laws : Prop where
  bound : ∀ {E : Fam}, InQ E → 9 * τ E ≤ 3 * (verts E).card + E.card
  four : PropFour ℕ

structure State (E : Fam) (V : Pts) (s : ℕ) : Prop where
  q : InQ E
  sub : verts E ⊆ V
  eq : 3 * V.card + E.card = 9 * τ E + s

abbrev Forced (E : Fam) (x : ℕ) := ¬ Available E x
abbrev Apart (E : Fam) (x y : ℕ) := ∀ e ∈ E, x ∈ e → y ∉ e

variable {E F : Fam} {V T U e f : Pts} {s x y z : ℕ}

lemma more (h : IsTransversal E T) (i : T ⊆ U) : IsTransversal E U := by
  intro e he
  obtain ⟨a,ha⟩ := h e he
  exact ⟨a,Finset.mem_inter.mpr ((Finset.mem_inter.mp ha).imp_right (@i a))⟩

lemma opt (h : IsTransversal E T) (i : T.card ≤ τ E) : Minimum E T :=
  ⟨h,i.antisymm (tau_le h)⟩

lemma hit (a : x ∈ e) (b : x ∈ T) : (e ∩ T).Nonempty :=
  ⟨x,Finset.mem_inter.mpr ⟨a,b⟩⟩

lemma unionCover (a : IsTransversal E T) (b : IsTransversal F T) : IsTransversal (E ∪ F) T :=
  fun e he => (Finset.mem_union.mp he).elim (a e) (b e)

lemma addCover (a : IsTransversal E T) (b : (e ∩ T).Nonempty) : IsTransversal (insert e E) T := by
  intro f hf
  rcases Finset.mem_insert.mp hf with rfl|h
  · exact b
  exact a _ h

lemma save (a : IsTransversal E T) (b : IsTransversal F U) (i : V ⊆ T) (j : V ⊆ U) :
    τ (E ∪ F) + V.card ≤ T.card + U.card := by
  have := tau_le (a.union b)
  have := Finset.card_le_card (Finset.subset_inter i j)
  have := Finset.card_union_add_card_inter T U
  omega

lemma restore (a : IsTransversal (del E {x}) T) : IsTransversal E (insert x T) := by
  simpa [Finset.union_comm] using a.of_del

lemma memD : e ∈ del E {x} ↔ e ∈ E ∧ x ∉ e := by simp [mem_del]

lemma inc1 : e ∈ Inc E {x} ↔ e ∈ E ∧ x ∈ e := by simp [mem_inc]

lemma incDeg (E : Fam) (x : ℕ) : (Inc E {x}).card = deg E x := by
  unfold deg
  congr 1
  ext
  simp [inc1]

lemma delCount (E : Fam) (x : ℕ) : deg E x + (del E {x}).card = E.card := by
  rw [← incDeg, inc_card_add_del]

lemma pos (a : x ∈ verts E) : 0 < deg E x := by
  obtain ⟨e,he,hx⟩ := mem_verts.mp a
  exact Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hx⟩⟩

lemma supp (a : 0 < deg E x) : x ∈ verts E := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp a
  exact mem_verts.mpr ⟨e,Finset.mem_filter.mp he⟩

lemma degSub (h : F ⊆ E) (x : ℕ) : deg F x ≤ deg E x :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma delGround (h : verts E ⊆ V) (x : ℕ) : verts (del E {x}) ⊆ V.erase x := by
  intro z hz
  have h1 := Finset.mem_sdiff.mp (LeafProof.ground_del h {x} hz)
  exact Finset.mem_erase.mpr ⟨fun e => h1.2 (Finset.mem_singleton.mpr e),h1.1⟩

lemma noSave (q : InQ E) (a : Forced E x) : τ (del E {x}) = τ E := by
  refine (q.clean.tau_mono (del_subset ..)).antisymm ?_
  by_contra! h
  obtain ⟨T,t⟩ := (q.clean.mono (del_subset E {x})).opt
  have := Finset.card_insert_le x T
  have := t.2
  exact a ⟨_, opt (restore t.1) (by omega), Finset.mem_insert_self ..⟩

lemma incompatible (q : InQ E) (a : Available E x) (b : ¬ Compatible E x y) :
    Forced (del E {x}) y := by
  rintro ⟨T,t,h⟩
  have := Finset.card_insert_le x T
  have := t.2
  have := a.drop q.clean
  exact b ⟨_,opt (restore t.1) (by omega),Finset.mem_insert_self ..,Finset.mem_insert_of_mem h⟩

lemma neighbor (q : InQ E) (a : Available E x) (d : deg E x = 1)
    (he : e ∈ E) (hx : x ∈ e) (hy : y ∈ e) : Forced (del E {x}) y := by
  rintro ⟨T,t,h⟩
  obtain ⟨f,_,_,uniq⟩ := LeafProof.unique_edge d
  have cov : IsTransversal E T := by
    intro g hg
    by_cases k : x ∈ g
    · rw [uniq g hg k, ← uniq e he hx]
      exact hit hy h
    exact t.1 _ (memD.mpr ⟨hg,k⟩)
  have := tau_le cov
  have := t.2
  have := a.drop q.clean
  omega

set_option linter.concreteInstances false
variable [laws : Laws]
include laws

lemma budget (q : InQ E) (h : verts E ⊆ V) : 9 * τ E ≤ 3 * V.card + E.card :=
  (Laws.bound q).trans (by have := Finset.card_le_card h; omega)

lemma state (q : InQ E) (h : verts E ⊆ V) : ∃ s, State E V s :=
  ⟨_, q, h, (Nat.add_sub_of_le (budget q h)).symm⟩

lemma State.full (a : State E V s) (b : s < 3) : verts E = V := by
  have := a.eq
  have := Laws.bound a.q
  exact Finset.eq_of_subset_of_card_le a.sub (by omega)

lemma State.pair (a : State E V 0) (hx : x ∈ V) (hy : y ∈ V) : Compatible E x y := by
  rw [← a.full (by decide)] at hx hy
  have := a.eq
  have := Finset.card_le_card a.sub
  exact tight_pair Laws.bound Laws.four a.q (by omega) x hx y hy

lemma State.notLeaf (a : State E V 0) (x : ℕ) : deg E x ≠ 1 := by
  have := a.eq
  have := Finset.card_le_card a.sub
  exact tight_no_leaf Laws.bound Laws.four a.q (by omega) x

lemma State.charge (a : State E V s) (hx : x ∈ V) (b : Forced E x) :
    3 + deg E x ≤ s := by
  have := budget (a.q.mono (del_subset E {x})) (delGround a.sub x)
  have := noSave a.q b
  have := delCount E x
  have := Finset.card_erase_add_one hx
  have := a.eq
  omega

lemma State.delete (a : State E V s) (hx : x ∈ V) :
    ∃ r, State (del E {x}) (V.erase x) r ∧
    r + 3 + deg E x + 9 * τ (del E {x}) = s + 9 * τ E := by
  obtain ⟨r,b⟩ := state (a.q.mono (del_subset E {x})) (delGround a.sub x)
  have := delCount E x
  have := Finset.card_erase_add_one hx
  have := a.eq
  have := b.eq
  exact ⟨r,b,by omega⟩

lemma State.avail (a : State E V s) (b : s ≤ 3) (hx : x ∈ verts E) : Available E x := by
  by_contra h
  have := a.charge (a.sub hx) h
  have := pos hx
  omega

lemma State.gapTight (a : State E (verts E) 0) (j : Joined E) (n : E.Nonempty) :
    (verts E).card = E.card + 2 := by
  have ht : 3 * (verts E).card + E.card ≤ 9 * τ E := by have := a.eq; omega
  have hp : Piece E := ⟨n,a.q.clean,LeafProof.critical Laws.bound a.q ht,j⟩
  have hb := tight_bare Laws.bound Laws.four a.q ht
  have := a.q.gap E (Finset.Subset.refl _) n
  rcases (Laws.four E E a.q.admiss hp).bound with h|h
  · unfold excess pot potOn at h
    rw [hb.zero,a.q.bill] at h
    omega
  · have he := h.1
    unfold pot potOn at he
    rw [a.q.bill] at he
    omega
