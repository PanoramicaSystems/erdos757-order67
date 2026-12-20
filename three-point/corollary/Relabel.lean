import ShadowProof

/-!
## Transport from any infinite type to natural labels

The embedding goes from naturals into the original type. Only a finite
set, including all retained isolates, needs to be in its range.
-/
namespace Descent.Transfer
open OpenProblemsLab.HY Liu757

variable {α β : Type} [DecidableEq α] [DecidableEq β]

lemma enough [Infinite α] (V : Finset α) :
    ∃ f : ℕ ↪ α, ∀ x ∈ V, ∃ i, f i = x := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨Infinite.natEmbedding α,by simp⟩
  | @insert a V _ ih =>
    obtain ⟨f,h⟩ := ih
    by_cases e : ∃ i, f i = a
    · exact ⟨f,fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl|m
        · exact e
        exact h x m⟩
    let g : ℕ → α := fun n => Nat.casesOn n a (fun i => f i)
    have inj : Function.Injective g := by
      rintro (_|i) (_|j) eq
      · rfl
      · exact (e ⟨j,eq.symm⟩).elim
      · exact (e ⟨i,eq⟩).elim
      exact congrArg Nat.succ (f.injective eq)
    refine ⟨⟨g,inj⟩,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|m
    · exact ⟨0,rfl⟩
    obtain ⟨i,hi⟩ := h x m
    exact ⟨i+1,hi⟩

omit [DecidableEq α] [DecidableEq β] in
lemma recover (f : α ↪ β) {S : Finset β} (h : ∀ x ∈ S, ∃ i, f i = x) :
    ∃ T, Finset.map f T = S := by
  refine ⟨S.preimage f f.injective.injOn,?_⟩
  ext x
  simp only [Finset.mem_map,Finset.mem_preimage]
  constructor
  · rintro ⟨i,m,rfl⟩
    exact m
  intro m
  obtain ⟨i,rfl⟩ := h x m
  exact ⟨i,m,rfl⟩

def onEdges (f : α ↪ β) : Finset α ↪ Finset β := ⟨Finset.map f,Finset.map_injective f⟩

lemma supportMap (f : α ↪ β) (E : Family α) :
    verts (E.map (onEdges f)) = (verts E).map f := by
  ext x
  constructor
  · intro m
    obtain ⟨_,he,xe⟩ := mem_verts.mp m
    obtain ⟨e,hem,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨i,ie,rfl⟩ := Finset.mem_map.mp xe
    exact Finset.mem_map.mpr ⟨i,mem_verts.mpr ⟨e,hem,ie⟩,rfl⟩
  intro m
  obtain ⟨i,mi,rfl⟩ := Finset.mem_map.mp m
  obtain ⟨e,he,ie⟩ := mem_verts.mp mi
  exact mem_verts.mpr ⟨e.map f, Finset.mem_map.mpr ⟨e,he,rfl⟩, Finset.mem_map.mpr ⟨i,ie,rfl⟩⟩

lemma pullQ (f : α ↪ β) {E : Family α} (h : InQ (E.map (onEdges f))) : InQ E := by
  have im : ∀ {e}, e ∈ E → e.map f ∈ E.map (onEdges f) :=
    fun {e} he => Finset.mem_map.mpr ⟨e,he,rfl⟩
  have tri : ∀ {a b c}, ({a,b,c} : Finset α) ∈ E →
      ({f a,f b,f c} : Finset β) ∈ E.map (onEdges f) := by
    intro a b c t
    simpa only [Finset.map_insert,Finset.map_singleton] using im t
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro e he
    simpa only [Finset.card_map] using h.l3.card3 _ (im he)
  · intro e he d hd ne
    have l := h.l3.linear _ (im he) _ (im hd) (fun t => ne (Finset.map_inj.mp t))
    rwa [← Finset.map_inter,Finset.card_map] at l
  · rintro g hg ⟨a,b,c,d,e⟩
    exact h.f7 (f ∘ g) (f.injective.comp hg) ⟨tri a,tri b,tri c,tri d,tri e⟩
  · rintro g hg ⟨a,b,c,d,e,i⟩
    exact h.q8 (f ∘ g) (f.injective.comp hg) ⟨tri a,tri b,tri c,tri d,tri e,tri i⟩
  intro F sub ne
  have t := h.gap (F.map (onEdges f)) (Finset.map_subset_map.mpr sub)
    (Finset.map_nonempty.mpr ne)
  rwa [supportMap,Finset.card_map,Finset.card_map] at t

lemma liftCover (f : α ↪ β) {E : Family α} {T : Finset α} (c : IsTransversal E T) :
    IsTransversal (E.map (onEdges f)) (T.map f) := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp he
  change (d.map f ∩ T.map f).Nonempty
  rw [← Finset.map_inter,Finset.map_nonempty]
  exact c d hd

/-- Sides in the shadow graph of the original family on the full ground. -/
def Cut (E : Family α) (V X Y : Finset α) : Prop :=
  X ⊆ V ∧ Y ⊆ V ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧
  (∀ e ∈ E, Disjoint e X ∨ Disjoint e Y) ∧ (V \ (X ∪ Y)).card ≤ 3

lemma pullCut (f : ℕ ↪ β) {E : Fam} {V X Y : Pts}
    (c : Cut (E.map (onEdges f)) (V.map f) (X.map f) (Y.map f)) :
    Shadow.Sides E V X Y ∧ (V \ (X ∪ Y)).card ≤ 3 := by
  obtain ⟨x,y,n,m,d,a,b⟩ := c
  rw [← Finset.map_union,← Finset.map_sdiff,Finset.card_map] at b
  refine ⟨⟨Finset.map_subset_map.mp x,Finset.map_subset_map.mp y,Finset.map_nonempty.mp n,
    Finset.map_nonempty.mp m,(Finset.disjoint_map f).mp d,?_⟩,b⟩
  intro e he
  exact (a (e.map f) (Finset.mem_map.mpr ⟨e,he,rfl⟩)).imp
    (Finset.disjoint_map f).mp (Finset.disjoint_map f).mp

set_option linter.concreteInstances false in
lemma cut_bound [Infinite α] [Forward.Laws] {E : Family α} {V X Y : Finset α}
    (h : InQ E) (sv : verts E ⊆ V) (big : 14 < V.card) (c : Cut E V X Y) :
    9 * τ E + 3 ≤ 4 * V.card := by
  obtain ⟨f,a⟩ := enough V
  obtain ⟨W,rfl⟩ := recover f a
  obtain ⟨U,rfl⟩ := recover f (fun x hx => a x (c.1 hx))
  obtain ⟨Z,rfl⟩ := recover f (fun x hx => a x (c.2.1 hx))
  obtain ⟨H,rfl⟩ := recover (onEdges f) (S := E) (fun e he =>
    recover f (fun x hx => a x (sv (mem_verts.mpr ⟨e,he,hx⟩))))
  rw [supportMap,Finset.map_subset_map] at sv
  rw [Finset.card_map] at big ⊢
  obtain ⟨sep,small⟩ := pullCut f c
  have q := pullQ f h
  have u := Shadow.cutBound q sv big sep small
  obtain ⟨T,t⟩ := q.clean.opt
  have l := tau_le (liftCover f t.1)
  rw [Finset.card_map,t.2] at l
  omega

end Descent.Transfer
