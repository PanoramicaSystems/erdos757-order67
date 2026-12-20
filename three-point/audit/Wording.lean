import OPL.Liu757.Imports

/-!
## A second specification in elementary finite-set language

This file imports only the original list of Mathlib imports. In particular
there is no import of any hypergraph definition or theorem. The cover number
is specified by existence and a lower bound, with covers on the support.
-/
namespace Wording757

abbrev Points := Finset ℕ
abbrev Family := Finset Points

def support (H : Family) : Points := H.biUnion (fun e => e)

def triples (H : Family) : Prop :=
  (∀ e ∈ H, e.card = 3) ∧
  (∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1) ∧
  (∀ G ⊆ H, G.Nonempty → (support G).card ≥ G.card + 2)

def noSeven (H : Family) : Prop :=
  ∀ f : Fin 7 → ℕ, Function.Injective f →
    ¬ ({f 0,f 1,f 2} ∈ H ∧ {f 0,f 3,f 4} ∈ H ∧ {f 0,f 5,f 6} ∈ H ∧
       {f 1,f 3,f 5} ∈ H ∧ {f 2,f 4,f 6} ∈ H)

def noEight (H : Family) : Prop :=
  ∀ f : Fin 8 → ℕ, Function.Injective f →
    ¬ ({f 6,f 0,f 1} ∈ H ∧ {f 7,f 1,f 2} ∈ H ∧ {f 6,f 2,f 3} ∈ H ∧
       {f 7,f 3,f 4} ∈ H ∧ {f 6,f 4,f 5} ∈ H ∧ {f 7,f 5,f 0} ∈ H)

def connected (H : Family) : Prop :=
  ∀ A B : Family, H = A ∪ B → Disjoint A B → A.Nonempty → B.Nonempty →
    ∃ x ∈ support A, x ∈ support B

def hits (H : Family) (T : Points) : Prop := ∀ e ∈ H, ∃ x ∈ e, x ∈ T

def leastCover (H : Family) (k : ℕ) : Prop :=
  (∃ T ⊆ support H, hits H T ∧ T.card = k) ∧
  (∀ T ⊆ support H, hits H T → k ≤ T.card)

def split (H : Family) : Prop :=
  ∃ A B : Family, H = A ∪ B ∧ Disjoint A B ∧ 2 ≤ A.card ∧ 2 ≤ B.card ∧
    (support A ∩ support B).card = 3

def forbidden (H : Family) : Prop :=
  triples H ∧ noSeven H ∧ noEight H ∧ connected H ∧
  14 < (support H).card ∧
  (∃ k : ℕ, leastCover H k ∧ 3 * (support H).card + H.card = 9 * k) ∧
  split H

end Wording757
