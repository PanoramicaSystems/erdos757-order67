import Questions

/-! The cut condition is equivalent, for each particular deleted set, to two
surviving vertices with no walk between them in the original shadow. -/
namespace Questions757

variable {α : Type} [DecidableEq α]
variable {E : Finset (Finset α)} {V X Y C : Finset α} {r : α → α → Prop}

def sides (E : Finset (Finset α)) (V X Y : Finset α) : Prop :=
  X ⊆ V ∧ Y ⊆ V ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧
    ∀ e ∈ E, Disjoint e X ∨ Disjoint e Y

theorem from_sides
    (spec : ∀ u v, r u v ↔ u ≠ v ∧ ∃ e ∈ E, u ∈ e ∧ v ∈ e)
    (s : sides E V X Y) :
    separates r V (V \ (X ∪ Y)) := by
  obtain ⟨sx,sy,⟨x,hx⟩,⟨y,hy⟩,d,sep⟩ := s
  refine ⟨Finset.sdiff_subset,x,Finset.mem_sdiff.mpr ⟨sx hx,?_⟩,
    y,Finset.mem_sdiff.mpr ⟨sy hy,?_⟩,?_⟩
  · exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hx)
  · exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hy)
  have closed : ∀ z, Relation.ReflTransGen (step r V (V \ (X ∪ Y))) x z → z ∈ X := by
    intro z path
    induction path with
    | refl => exact hx
    | @tail u v _ edge ihu =>
      have h := Finset.mem_sdiff.mp edge.2.1
      by_contra no
      have vy : v ∈ Y := by
        by_contra vy
        exact h.2 (Finset.mem_sdiff.mpr ⟨h.1,fun hv => (Finset.mem_union.mp hv).elim no vy⟩)
      obtain ⟨_,e,he,a,b⟩ := (spec u v).mp edge.2.2
      rcases sep e he with t|t
      · exact Finset.disjoint_left.mp t a ihu
      exact Finset.disjoint_left.mp t b vy
  exact fun h => Finset.disjoint_left.mp d (closed y h) hy

theorem to_sides
    (spec : ∀ u v, r u v ↔ u ≠ v ∧ ∃ e ∈ E, u ∈ e ∧ v ∈ e)
    (s : separates r V C) :
    ∃ X Y, sides E V X Y ∧ V \ (X ∪ Y) = C := by
  classical
  obtain ⟨sub,x,hx,y,hy,sep⟩ := s
  let P := Relation.ReflTransGen (step r V C) x
  let A := (V \ C).filter P
  let B := (V \ C) \ A
  have i : A ⊆ V \ C := Finset.filter_subset _ _
  have j : B ⊆ V \ C := Finset.sdiff_subset
  have d : Disjoint A B :=
    Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp k).2 h
  refine ⟨A,B,⟨i.trans Finset.sdiff_subset,j.trans Finset.sdiff_subset,
    ⟨x,Finset.mem_filter.mpr ⟨hx,.refl⟩⟩,
    ⟨y,Finset.mem_sdiff.mpr ⟨hy,fun h => sep (Finset.mem_filter.mp h).2⟩⟩,d,?_⟩,?_⟩
  · intro e he
    by_cases h : Disjoint e A
    · exact Or.inl h
    obtain ⟨u,hu,a⟩ := Finset.not_disjoint_iff.mp h
    refine Or.inr (Finset.disjoint_left.mpr ?_)
    intro v hv b
    have ne : u ≠ v := by
      rintro rfl
      exact Finset.disjoint_left.mp d a b
    have link := (spec u v).mpr ⟨ne,e,he,hu,hv⟩
    have path : P u := (Finset.mem_filter.mp a).2
    have step' : step r V C u v := ⟨i a,j b,link⟩
    exact (Finset.mem_sdiff.mp b).2 (Finset.mem_filter.mpr ⟨j b,path.tail step'⟩)
  · have eq : A ∪ B = V \ C := Finset.union_sdiff_of_subset i
    rw [eq]
    ext z
    simp only [Finset.mem_sdiff]
    exact ⟨fun h => Classical.byContradiction fun no => h.2 ⟨h.1,no⟩,fun hz => ⟨sub hz,fun h => h.2 hz⟩⟩

theorem path_minimum
    (spec : ∀ u v, r u v ↔ u ≠ v ∧ ∃ e ∈ E, u ∈ e ∧ v ∈ e) {k : ℕ} :
    connectivity r V k ↔
      (∀ X Y, sides E V X Y → k ≤ (V \ (X ∪ Y)).card) ∧
      ∃ X Y, sides E V X Y ∧ (V \ (X ∪ Y)).card = k := by
  constructor
  · rintro ⟨⟨C,h,e⟩,low⟩
    obtain ⟨X,Y,s,eq⟩ := to_sides spec h
    exact ⟨fun _ _ t => low ⟨_,from_sides spec t,rfl⟩,X,Y,s,congrArg Finset.card eq |>.trans e⟩
  rintro ⟨low,X,Y,s,e⟩
  refine ⟨⟨_,from_sides spec s,e⟩,?_⟩
  rintro _ ⟨C,h,rfl⟩
  obtain ⟨U,W,p,rfl⟩ := to_sides spec h
  exact low _ _ p

end Questions757
#print axioms Questions757.path_minimum
