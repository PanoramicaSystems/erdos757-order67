import Capacity

/-!
## Nine residue classes and the interior of the eleven-point block

Finite data from the chain of 7bkzb8 and wearewell124578, using the
six through eleven point rows in the supplied Sharp.md. The three
smallest rows are nested subfamilies containing the progression 0,49,98.
Each certificate need only bound a maximum from above.
-/
namespace Progression757.Chain
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem goodBlock : Good O := by unfold Good; decide +kernel

lemma seed3 : State {0,49,98} 0 49 3 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,goodBlock.sub (by decide +kernel),?_⟩
  intro T s f
  exact capacity (a := 0) (d := 49) (h := 1) (S := ∅)
    (L := [{0,49,98}])
    (M := [{0},{49}])
    (by decide +kernel) (by decide +kernel) s (by simpa using f)

lemma seed4 : State {0,49,75,98} 0 49 4 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,goodBlock.sub (by decide +kernel),?_⟩
  intro T s f
  exact capacity (a := 0) (d := 49) (h := 2) (S := ∅)
    (L := [{0,49,98}])
    (M := [{0},{49}])
    (by decide +kernel) (by decide +kernel) s (by simpa using f)

lemma seed5 : State {0,49,75,83,98} 0 49 5 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,goodBlock.sub (by decide +kernel),?_⟩
  intro T s f
  exact capacity (a := 0) (d := 49) (h := 3) (S := ∅)
    (L := [{0,49,98}])
    (M := [{0},{49}])
    (by decide +kernel) (by decide +kernel) s (by simpa using f)

lemma seed6 : State {0,49,75,98,101,121} 0 101 6 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,goodBlock.sub (by decide +kernel),?_⟩
  intro T s f
  exact capacity (a := 0) (d := 101) (h := 3) (S := ∅)
    (L := [{0,49,98},{49,75,101},{75,98,121}])
    (M := [{0},{101},{75,98,121}])
    (by decide +kernel) (by decide +kernel) s (by simpa using f)

lemma seed7 : State {49,75,83,98,117,121,159} 49 26 7 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,goodBlock.sub (by decide +kernel),?_⟩
  intro T s f
  exact capacity (a := 49) (d := 26) (h := 4) (S := ∅)
    (L := [{49,83,117},{75,98,121},{75,117,159},{83,121,159}])
    (M := [{49},{75},{83,121,159}])
    (by decide +kernel) (by decide +kernel) s (by simpa using f)

lemma seed8 : State {0,49,75,83,98,117,121,159} 0 159 8 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,goodBlock.sub (by decide +kernel),?_⟩
  intro T s f
  exact capacity (a := 0) (d := 159) (h := 4) (S := ∅)
    (L := [{0,49,98},{49,83,117},{75,98,121},{75,117,159},{83,121,159}])
    (M := [{0},{159},{49,83,117},{75,98,121}])
    (by decide +kernel) (by decide +kernel) s (by simpa using f)

lemma seed9 : State {0,49,75,83,98,101,117,119,121} 0 75 9 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,goodBlock.sub (by decide +kernel),?_⟩
  intro T s f
  exact capacity (a := 0) (d := 75) (h := 5) (S := ∅)
    (L := [{0,49,98},{49,75,101},{49,83,117},{75,98,121},{83,101,119},{117,119,121}])
    (M := [{0},{75},{49,83,117},{83,101,119},{117,119,121}])
    (by decide +kernel) (by decide +kernel) s (by simpa using f)

lemma seed10 : State {0,49,75,83,98,101,117,119,121,159} 0 159 10 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,goodBlock.sub (by decide +kernel),?_⟩
  intro T s f
  exact capacity (a := 0) (d := 159) (h := 5) (S := ∅)
    (L := [{0,49,98},{49,75,101},{49,83,117},{75,98,121},{75,117,159},{83,101,119},{83,121,159},{117,119,121}])
    (M := [{0},{159},{49,75,101},{49,83,117},{75,98,121},{83,101,119},{117,119,121}])
    (by decide +kernel) (by decide +kernel) s (by simpa using f)

lemma seed11 : State {0,49,75,83,98,101,117,119,121,159,269} 0 75 11 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,goodBlock.sub (by decide +kernel),?_⟩
  intro T s f
  exact capacity (a := 0) (d := 75) (h := 6) (S := ∅)
    (L := [{0,49,98},{49,75,101},{49,83,117},{49,159,269},{75,98,121},{75,117,159},{83,101,119},{83,121,159},{117,119,121}])
    (M := [{0},{75},{49,83,117},{49,159,269},{83,101,119},{83,121,159},{117,119,121}])
    (by decide +kernel) (by decide +kernel) s (by simpa using f)

theorem seeds {n : ℕ} (lo : 3 ≤ n) (hi : n ≤ 11) : ∃ X a d, State X a d n := by
  have : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,seed3⟩
  · exact ⟨_,_,_,seed4⟩
  · exact ⟨_,_,_,seed5⟩
  · exact ⟨_,_,_,seed6⟩
  · exact ⟨_,_,_,seed7⟩
  · exact ⟨_,_,_,seed8⟩
  · exact ⟨_,_,_,seed9⟩
  · exact ⟨_,_,_,seed10⟩
  · exact ⟨_,_,_,seed11⟩

lemma layerNone {T : Finset ℕ} (s : T ⊆ I) (f : Free (T ∪ ∅)) :
    T.card ≤ 6 ∧ (101 ∉ T → 119 ∉ T → T.card+1 ≤ 6) :=
  capacity (a := 101) (d := 18) (h := 5) (S := ∅)
    (L := [{49,75,101},{49,83,117},{75,98,121},{75,117,159},{83,101,119},{83,121,159},{117,119,121}])
    (M := [{101},{119},{49,83,117},{75,98,121},{75,117,159},{83,121,159}])
    (by decide +kernel) (by decide +kernel) s f

lemma layerLeft {T : Finset ℕ} (s : T ⊆ I) (f : Free (T ∪ {0})) :
    T.card ≤ 5 ∧ (101 ∉ T → 119 ∉ T → T.card+1 ≤ 5) :=
  capacity (a := 101) (d := 18) (h := 4) (S := {0})
    (L := [{49,98},{49,75,101},{49,83,117},{75,98,121},{75,117,159},{83,101,119},{83,121,159},{117,119,121}])
    (M := [{101},{119},{49,98},{49,83,117},{75,98,121},{75,117,159},{83,121,159}])
    (by decide +kernel) (by decide +kernel) s f

lemma layerRight {T : Finset ℕ} (s : T ⊆ I) (f : Free (T ∪ {269})) :
    T.card ≤ 5 ∧ (101 ∉ T → 119 ∉ T → T.card+1 ≤ 5) :=
  capacity (a := 101) (d := 18) (h := 4) (S := {269})
    (L := [{49,159},{49,75,101},{49,83,117},{75,98,121},{75,117,159},{83,101,119},{83,121,159},{117,119,121}])
    (M := [{101},{119},{49,159},{49,83,117},{75,98,121},{75,117,159},{83,121,159}])
    (by decide +kernel) (by decide +kernel) s f

end Progression757.Chain
