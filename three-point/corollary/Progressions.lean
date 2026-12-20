import OPL.Liu757.Core

/-!
## Real progressions in admissible finite sets

Adapted from Solution.lean, erdos757-eight-fifteenths, commit
c7e4f6785ac09c1636f9aaa63546f5990e16d8a7, lines 7092–7098 and 7121–7670.
The underlying lemmas are by Christopher Gilson / Open Problems Lab
in Erdos757-palomar at 0e256b516bda5c2f4c2b18f5b81cbc39dfc8e7c8,
OPL/Erdos757/LowerBound.lean and EightN.lean (Apache-2.0).
Changes for private review: only the needed excerpt, namespace and
imports changed, bounded quantifier syntax modernized. Use Basic.lean's verts, F7Free and mem_verts.
-/
namespace Progression757
open OpenProblemsLab.HY
set_option maxHeartbeats 15000000
open scoped Pointwise

/-- A Sidon set: all pairwise sums are distinct, apart from the coincidences forced by
commutativity of addition. Adapted from `IsSidon` in google-deepmind/formal-conjectures,
`FormalConjecturesForMathlib/Combinatorics/Basic.lean` (Apache-2.0). -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop := ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- The upstream `(4,5)` condition on a set of reals. -/
def Is45 (A : Set ℝ) : Prop := ∀ B ⊆ A, B.ncard = 4 → 11 ≤ (B - B).ncard

/-- Tries each disjunct of a goal `P₁ ∨ P₂ ∨ ... ∨ Pₖ` with `linarith`. -/
syntax "solve_disj" : tactic
macro_rules
  | `(tactic| solve_disj) =>
    `(tactic| first
      | (apply Or.inl; linarith)
      | (apply Or.inr; solve_disj)
      | linarith)

/-- Four distinct points of a `(4,5)`-set whose pairwise differences all lie in a list of at
most ten numbers give a contradiction. -/
lemma not45 {A : Set ℝ} (h : Is45 A) {a b c d : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (L : List ℝ) (hL : L.length ≤ 10)
    (hdiff : ∀ x ∈ [a, b, c, d], ∀ y ∈ [a, b, c, d], x - y ∈ L) : False := by
  have hB : ({a, b, c, d} : Set ℝ) ⊆ A := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d} : Set ℝ).ncard = 4 := by
    rw [Set.ncard_eq_toFinset_card']
    simp [Finset.card_insert_of_notMem, *]
  have h11 := h _ hB hcard
  have hsub : ({a, b, c, d} : Set ℝ) - {a, b, c, d} ⊆ ((L.toFinset : Finset ℝ) : Set ℝ) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_sub.1 hz
    have hx' : x ∈ [a, b, c, d] := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    have hy' : y ∈ [a, b, c, d] := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp
    simpa using hdiff x hx' y hy'
  have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at this
  have := L.toFinset_card_le
  omega

/-- Every `(4,5)`-set is weak Sidon (Ma–Tang, Prop. 2.2). -/
lemma weakSidon {A : Set ℝ} (h : Is45 A) {a b c d : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (hab : a ≠ b) (hcd : c ≠ d) (hs : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_contra hne
  push Not at hne
  have hac : a ≠ c := fun e => hne.1 e (by linarith)
  have had : a ≠ d := fun e => hne.2 e (by linarith)
  have hbc : b ≠ c := fun e => hne.2 (by linarith) e
  have hbd : b ≠ d := fun e => hne.1 (by linarith) e
  exact not45 h ha hb hc hd hab hac had hbc hbd hcd
    [0, a - b, b - a, a - c, c - a, a - d, d - a, c - d, d - c] (by simp)
    (by intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy ⊢
        rcases hx with rfl | rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl | rfl <;> solve_disj)


/- ## The A.P.-hypergraph of a finite set of reals -/

/-- Three-term arithmetic progressions `x < y < z`, `x + z = 2y`, inside `F`. -/
noncomputable def apTriples (F : Finset ℝ) : Finset (ℝ × ℝ × ℝ) :=
  (F ×ˢ F ×ˢ F).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 + t.2.2 = 2 * t.2.1)

/-- Edges of the A.P.-hypergraph `H(F)`: the 3-element sets that are arithmetic progressions. -/
noncomputable def apEdges (F : Finset ℝ) : Finset (Finset ℝ) :=
  (apTriples F).image (fun t => {t.1, t.2.1, t.2.2})

lemma mem_apTriples {F : Finset ℝ} {t : ℝ × ℝ × ℝ} : t ∈ apTriples F ↔
    t.1 ∈ F ∧ t.2.1 ∈ F ∧ t.2.2 ∈ F ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 + t.2.2 = 2 * t.2.1 := by
  simp [apTriples, and_assoc]

lemma mem_apEdges {F : Finset ℝ} {e : Finset ℝ} : e ∈ apEdges F ↔
    ∃ x y z, x ∈ F ∧ y ∈ F ∧ z ∈ F ∧ x < y ∧ y < z ∧ x + z = 2 * y ∧ e = {x, y, z} := by
  constructor
  · intro he
    obtain ⟨⟨x, y, z⟩, ht, rfl⟩ := Finset.mem_image.1 he
    rw [mem_apTriples] at ht
    exact ⟨x, y, z, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2, rfl⟩
  · rintro ⟨x, y, z, hx, hy, hz, hxy, hyz, hs, rfl⟩
    exact Finset.mem_image.2 ⟨(x, y, z), mem_apTriples.2 ⟨hx, hy, hz, hxy, hyz, hs⟩, rfl⟩

lemma apEdges_spec {F : Finset ℝ} {e : Finset ℝ} (he : e ∈ apEdges F) : e ⊆ F ∧ e.card = 3 := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, -, rfl⟩ := mem_apEdges.1 he
  refine ⟨?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem, Finset.card_pair (by linarith)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by linarith, by linarith⟩

/-- A subset of a weak Sidon set that contains no three-term progression is Sidon
(Ma–Tang, Lemma 2.3). -/
lemma isSidon_of_free {F S : Finset ℝ} (h : Is45 (F : Set ℝ)) (hSF : S ⊆ F)
    (hfree : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → x + z = 2 * y → False) :
    IsSidon (S : Set ℝ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hs
  simp only [Finset.mem_coe] at hi₁ hj₁ hi₂ hj₂
  have mid : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, b ≠ c → 2 * a = b + c → False := by
    intro a ha b hb c hc hbc habc
    rcases lt_or_gt_of_ne hbc with hlt | hlt
    · exact hfree b hb a ha c hc (by linarith) (by linarith) (by linarith)
    · exact hfree c hc a ha b hb (by linarith) (by linarith) (by linarith)
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
  · subst hi; subst hj
    left; constructor <;> linarith
  · subst hi; exact (mid i₁ hi₁ j₁ hj₁ j₂ hj₂ hj (by linarith)).elim
  · subst hj; exact (mid j₁ hj₁ i₁ hi₁ i₂ hi₂ hi (by linarith)).elim
  · exact weakSidon h (hSF hi₁) (hSF hi₂) (hSF hj₁) (hSF hj₂) hi hj hs

/- ## Linearity (Ma–Tang, Lemma 2.5) -/

/-- An A.P. `x < y < z` containing `p < q` is one of three progressions. -/
lemma ap_through {x y z p q : ℝ} (hxy : x < y) (hyz : y < z) (hs : x + z = 2 * y) (hpq : p < q)
    (hp : p = x ∨ p = y ∨ p = z) (hq : q = x ∨ q = y ∨ q = z) :
    (x = p ∧ y = q ∧ z = 2 * q - p) ∨ (x = p ∧ y = (p + q) / 2 ∧ z = q) ∨
      (x = 2 * p - q ∧ y = p ∧ z = q) := by
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  all_goals first
    | exact absurd hpq (by linarith)
    | (left; refine ⟨rfl, rfl, by linarith⟩)
    | (right; left; refine ⟨rfl, by linarith, rfl⟩)
    | (right; right; refine ⟨by linarith, rfl, rfl⟩)

/-- Two different progressions through the same two points `p < q` violate `(4,5)`. -/
lemma two_aps {A : Set ℝ} (h : Is45 A) {p q r s : ℝ} (hpq : p < q) (hp : p ∈ A) (hq : q ∈ A)
    (hr : r ∈ A) (hs : s ∈ A)
    (hrs : (r = 2 * q - p ∧ s = (p + q) / 2) ∨ (r = 2 * p - q ∧ s = (p + q) / 2) ∨
      (r = 2 * p - q ∧ s = 2 * q - p)) : False := by
  rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine not45 h hp hq hr hs (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
      [0, (q - p) / 2, -((q - p) / 2), q - p, p - q, 3 * (q - p) / 2, -(3 * (q - p) / 2),
        2 * (q - p), -(2 * (q - p))] (by simp) ?_
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> solve_disj
  · refine not45 h hp hq hr hs (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
      [0, (q - p) / 2, -((q - p) / 2), q - p, p - q, 3 * (q - p) / 2, -(3 * (q - p) / 2),
        2 * (q - p), -(2 * (q - p))] (by simp) ?_
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> solve_disj
  · refine not45 h hp hq hr hs (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
      [0, q - p, p - q, 2 * (q - p), -(2 * (q - p)), 3 * (q - p), -(3 * (q - p))] (by simp) ?_
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> solve_disj

/-- Two progressions in `F` that share two points `p < q` are the same progression. -/
lemma triple_unique {F : Finset ℝ} (h : Is45 (F : Set ℝ)) {x y z x' y' z' p q : ℝ}
    (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F) (hxy : x < y) (hyz : y < z) (hs : x + z = 2 * y)
    (hx' : x' ∈ F) (hy' : y' ∈ F) (hz' : z' ∈ F) (hxy' : x' < y') (hyz' : y' < z')
    (hs' : x' + z' = 2 * y') (hpq : p < q) (hpF : p ∈ F) (hqF : q ∈ F)
    (hp : p = x ∨ p = y ∨ p = z) (hq : q = x ∨ q = y ∨ q = z)
    (hp' : p = x' ∨ p = y' ∨ p = z') (hq' : q = x' ∨ q = y' ∨ q = z') :
    x = x' ∧ y = y' ∧ z = z' := by
  have h1 := ap_through hxy hyz hs hpq hp hq
  have h2 := ap_through hxy' hyz' hs' hpq hp' hq'
  have two := fun {r s : ℝ} (hr : r ∈ F) (hs : s ∈ F) => @two_aps _ h p q r s hpq hpF hqF hr hs
  rcases h1 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
    rcases h2 with ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩
  all_goals first
    | exact ⟨by linarith, by linarith, by linarith⟩
    | exact (two hz hy' (Or.inl ⟨by linarith, by linarith⟩)).elim
    | exact (two hz' hy (Or.inl ⟨by linarith, by linarith⟩)).elim
    | exact (two hx' hz (Or.inr (Or.inr ⟨by linarith, by linarith⟩))).elim
    | exact (two hx hz' (Or.inr (Or.inr ⟨by linarith, by linarith⟩))).elim
    | exact (two hx' hy (Or.inr (Or.inl ⟨by linarith, by linarith⟩))).elim
    | exact (two hx hy' (Or.inr (Or.inl ⟨by linarith, by linarith⟩))).elim

lemma apEdges_linear_aux {F : Finset ℝ} (h : Is45 (F : Set ℝ)) {e f : Finset ℝ}
    (he : e ∈ apEdges F) (hf : f ∈ apEdges F) {p q : ℝ} (hpq : p < q) (hpe : p ∈ e)
    (hqe : q ∈ e) (hpf : p ∈ f) (hqf : q ∈ f) : e = f := by
  have hpF := (apEdges_spec he).1 hpe
  have hqF := (apEdges_spec he).1 hqe
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hs, rfl⟩ := mem_apEdges.1 he
  obtain ⟨x', y', z', hx', hy', hz', hxy', hyz', hs', rfl⟩ := mem_apEdges.1 hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpe hqe hpf hqf
  obtain ⟨rfl, rfl, rfl⟩ := triple_unique h hx hy hz hxy hyz hs hx' hy' hz' hxy' hyz' hs' hpq
    hpF hqF hpe hqe hpf hqf
  rfl

/-- The A.P.-hypergraph of a `(4,5)`-set is linear (Ma–Tang, Lemma 2.5). -/
lemma apEdges_linear {F : Finset ℝ} (h : Is45 (F : Set ℝ)) :
    ∀ e ∈ apEdges F, ∀ f ∈ apEdges F, e ≠ f → (e ∩ f).card ≤ 1 := by
  intro e he f hf hef
  by_contra hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 hc)
  rw [Finset.mem_inter] at ha hb
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact hef (apEdges_linear_aux h he hf hlt ha.1 hb.1 ha.2 hb.2)
  · exact hef (apEdges_linear_aux h he hf hlt hb.1 ha.1 hb.2 ha.2)

/- ## The excluded configuration `F₇` (Ma–Tang, Lemma 5.2, cited there from Gyárfás–Lehel 1995) -/

/-- A 3-element edge `{a, b, c}` of `H(F)`: one of its points is the average of the others. -/
lemma ap3 {F : Finset ℝ} {a b c : ℝ} (he : ({a, b, c} : Finset ℝ) ∈ apEdges F) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (2 * a = b + c ∨ 2 * b = a + c ∨ 2 * c = a + b) ∧ a ∈ F ∧ b ∈ F ∧ c ∈ F := by
  have hsub := (apEdges_spec he).1
  refine ⟨?_, hsub (by simp), hsub (by simp), hsub (by simp)⟩
  obtain ⟨x, y, z, -, -, -, hxy, hyz, hs, heq⟩ := mem_apEdges.1 he
  have hy : y ∈ ({a, b, c} : Finset ℝ) := by rw [heq]; simp
  have hsum := congrArg (fun s : Finset ℝ => s.sum id) heq
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc,
    Finset.sum_insert (by simp [hxy.ne, (hxy.trans hyz).ne]), Finset.sum_pair hyz.ne] at hsum
  simp only [id] at hsum
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · left; linarith
  · right; left; linarith
  · right; right; linarith

/-- The A.P.-hypergraph of a `(4,5)`-set contains no copy of `F₇`. Every one of the
`3⁵ = 243` ways to place the middle terms forces two of the seven points to coincide or
four of them to violate the weak Sidon property. -/
lemma apEdges_F7Free {F : Finset ℝ} (h : Is45 (F : Set ℝ)) : F7Free (apEdges F) := by
  intro g hg ⟨e1, e2, e3, e4, e5⟩
  obtain ⟨h1, m0, m1, m2⟩ := ap3 e1 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h2, -, m3, m4⟩ := ap3 e2 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h3, -, m5, m6⟩ := ap3 e3 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h4, -, -, -⟩ := ap3 e4 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h5, -, -, -⟩ := ap3 e5 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  have hmem : ∀ i, g i ∈ F := by intro i; fin_cases i <;> assumption
  have hws : ∀ a b c d : Fin 7, a ≠ b → c ≠ d → a ≠ c → a ≠ d → g a + g b = g c + g d →
      False := by
    intro a b c d hab hcd hac had hs
    rcases weakSidon h (hmem a) (hmem b) (hmem c) (hmem d) (hg.ne hab) (hg.ne hcd) hs with
      ⟨e, -⟩ | ⟨e, -⟩
    · exact hac (hg e)
    · exact had (hg e)
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;>
    rcases h5 with h5 | h5 | h5
  · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2)
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-4/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (4/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2)
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 2 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 4 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/6) * h1 + (1/6) * h2 + (-1/3) * h3 + (-1/6) * h4 + (-1/6) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (4/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (4/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (4/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (4/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 2 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/6) * h1 + (-1/3) * h2 + (1/6) * h3 + (-1/6) * h4 + (-1/6) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-1/6) * h2 + (-1/6) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-1/6) * h2 + (-1/6) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-1/6) * h2 + (-1/6) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5)
  · exact absurd (by linear_combination (2/9) * h1 + (-4/9) * h2 + (-1/9) * h3 + (1/9) * h4 + (-2/9) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact hws 0 4 1 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h4)
  · exact absurd (by linear_combination (4/9) * h1 + (-2/9) * h2 + (1/9) * h3 + (-4/9) * h4 + (2/9) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact hws 0 3 4 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (4/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (4/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 4 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (4/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (4/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact hws 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/9) * h1 + (-1/9) * h2 + (-4/9) * h3 + (1/9) * h4 + (-2/9) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (4/9) * h1 + (1/9) * h2 + (-2/9) * h3 + (-4/9) * h4 + (2/9) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 4 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact hws 0 6 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h3 + (1) * h4)
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (1/6) * h2 + (1/6) * h3 + (-1/6) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 2 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 2 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (1/6) * h2 + (1/6) * h3 + (-1/6) * h4 + (-1/6) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (1/3) * h2 + (-1/6) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 2 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (1/3) * h2 + (-1/6) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (1/3) * h2 + (-1/6) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact hws 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h4)
  · exact absurd (by linear_combination (-4/9) * h1 + (2/9) * h2 + (-1/9) * h3 + (1/9) * h4 + (-2/9) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 1 2 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5)
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 1 2 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (-2/9) * h1 + (4/9) * h2 + (1/9) * h3 + (-4/9) * h4 + (2/9) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (-1/6) * h2 + (1/3) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (-1/6) * h2 + (1/3) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 2 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 4 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (-1/6) * h2 + (1/3) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact hws 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h4)
  · exact absurd (by linear_combination (1/6) * h1 + (-1/3) * h2 + (1/6) * h3 + (1/3) * h4 + (-1/6) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (-1/6) * h2 + (1/3) * h3 + (2/3) * h4 + (1/6) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-1/6) * h2 + (-1/6) * h3 + (-1/3) * h4 + (1/6) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 4 1 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h4)
  · exact absurd (by linear_combination (1/6) * h1 + (1/6) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-1/6) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 6 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h3 + (1) * h4)
  · exact absurd (by linear_combination (-4/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (4/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-4/3) * h2 + (-1/3) * h3 + (4/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 3 1 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-2/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact hws 0 1 3 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact hws 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h4)
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact hws 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/9) * h1 + (1/9) * h2 + (4/9) * h3 + (-4/9) * h4 + (2/9) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-4/9) * h1 + (-1/9) * h2 + (2/9) * h3 + (1/9) * h4 + (-2/9) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5)
  · exact absurd (by linear_combination (-4/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (4/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact hws 0 5 1 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact hws 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-4/3) * h3 + (4/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (-1/6) * h2 + (-1/6) * h3 + (1/6) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact hws 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5)
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact hws 0 5 1 2 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5)
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 2 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 2 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (4/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (4/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (4/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (4/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/9) * h1 + (4/9) * h2 + (-2/9) * h3 + (-4/9) * h4 + (2/9) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 2 1 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 2 1 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5)
  · exact absurd (by linear_combination (-1/9) * h1 + (2/9) * h2 + (-4/9) * h3 + (1/9) * h4 + (-2/9) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact hws 0 6 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h3 + (1) * h4)
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/6) * h1 + (2/3) * h2 + (1/6) * h3 + (-1/6) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 4 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (1/9) * h1 + (-2/9) * h2 + (4/9) * h3 + (-4/9) * h4 + (2/9) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 4 1 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h4)
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/9) * h1 + (-4/9) * h2 + (2/9) * h3 + (1/9) * h4 + (-2/9) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact hws 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 4 1 2 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5)
  · exact hws 0 6 1 2 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-4/3) * h2 + (2/3) * h3 + (4/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-4/3) * h3 + (4/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact hws 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5)
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (-2/3) * h2 + (-1/6) * h3 + (1/6) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact hws 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5)
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/6) * h1 + (1/6) * h2 + (2/3) * h3 + (-1/6) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact hws 0 3 1 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5)
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact hws 0 1 3 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5)
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (-1/6) * h2 + (-2/3) * h3 + (1/6) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact hws 0 1 4 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/2) * h2 + (-1/2) * h3 + (1/2) * h4)
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 3 2 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/2) * h1 + (-1/2) * h3 + (1/2) * h4)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-4/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (4/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (4/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-4/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 5 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/2) * h1 + (-1/2) * h2 + (1/2) * h4)

/-- The middle point of a three-term progression `{x, y, z}` is `(x + y + z) / 3`. -/
noncomputable def mid (e : Finset ℝ) : ℝ := (∑ x ∈ e, x) / 3

lemma mid_eq {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hs : x + z = 2 * y) :
    mid {x, y, z} = y := by
  unfold mid
  have hx : x ∉ ({y, z} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by linarith, by linarith⟩
  rw [Finset.sum_insert hx, Finset.sum_pair (by linarith)]
  linarith

lemma mid_mem {F e : Finset ℝ} (he : e ∈ apEdges F) : mid e ∈ e := by
  obtain ⟨x, y, z, -, -, -, hxy, hyz, hs, rfl⟩ := mem_apEdges.1 he
  rw [mid_eq hxy hyz hs]
  simp

/-- A nonempty family of progressions of a `(4,5)`-set misses at least two points of its
vertex set as middles, so `|E| + 2 ≤ |V(E)|`. -/
lemma card_add_two_le {F : Finset ℝ} (h : Is45 (F : Set ℝ)) {E : Finset (Finset ℝ)}
    (hE : E ⊆ apEdges F) (hne : E.Nonempty) : E.card + 2 ≤ (verts E).card := by
  obtain ⟨e₀, he₀⟩ := hne
  have hVne : (verts E).Nonempty := by
    obtain ⟨x, y, z, -, -, -, -, -, -, rfl⟩ := mem_apEdges.1 (hE he₀)
    exact ⟨x, mem_verts.2 ⟨_, he₀, by simp⟩⟩
  set V := verts E
  set lo := V.min' hVne
  set hi := V.max' hVne
  -- every edge has a point strictly below and strictly above its middle
  have key : ∀ e ∈ E, mid e ∈ V ∧ mid e ≠ lo ∧ mid e ≠ hi := by
    intro e he
    obtain ⟨x, y, z, -, -, -, hxy, hyz, hs, rfl⟩ := mem_apEdges.1 (hE he)
    rw [mid_eq hxy hyz hs]
    have hx : x ∈ V := mem_verts.2 ⟨_, he, by simp⟩
    have hy : y ∈ V := mem_verts.2 ⟨_, he, by simp⟩
    have hz : z ∈ V := mem_verts.2 ⟨_, he, by simp⟩
    refine ⟨hy, fun h' => ?_, fun h' => ?_⟩
    · have := V.min'_le x hx; linarith
    · have := V.le_max' z hz; linarith
  have hlohi : lo ≠ hi := by
    obtain ⟨x, y, z, -, -, -, hxy, hyz, -, rfl⟩ := mem_apEdges.1 (hE he₀)
    have hx : x ∈ V := mem_verts.2 ⟨_, he₀, by simp⟩
    have hz : z ∈ V := mem_verts.2 ⟨_, he₀, by simp⟩
    have := V.min'_le x hx
    have := V.le_max' z hz
    intro h'; linarith
  have hsub : E.card ≤ ((V.erase lo).erase hi).card := by
    refine Finset.card_le_card_of_injOn mid ?_ ?_
    · intro e he
      obtain ⟨h1, h2, h3⟩ := key e he
      exact Finset.mem_erase.2 ⟨h3, Finset.mem_erase.2 ⟨h2, h1⟩⟩
    · intro e he f hf hef
      obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hs, rfl⟩ := mem_apEdges.1 (hE he)
      obtain ⟨x', y', z', hx', hy', hz', hxy', hyz', hs', rfl⟩ := mem_apEdges.1 (hE hf)
      have hyy : y = y' := by
        have := hef; simp only [mid_eq hxy hyz hs, mid_eq hxy' hyz' hs'] at this; exact this
      subst hyy
      rcases weakSidon h hx hz hx' hz' (by linarith) (by linarith) (by linarith) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; rfl
      · exact absurd h1 (by linarith)
  have hlo : lo ∈ V := V.min'_mem hVne
  have hhi : hi ∈ V.erase lo := Finset.mem_erase.2 ⟨hlohi.symm, V.max'_mem hVne⟩
  rw [Finset.card_erase_of_mem hhi, Finset.card_erase_of_mem hlo] at hsub
  have : 2 ≤ V.card := by
    have := Finset.card_le_card (Finset.insert_subset_iff.2 ⟨hlo, Finset.singleton_subset_iff.2 (V.max'_mem hVne)⟩)
    rwa [Finset.card_pair hlohi] at this
  omega

end Progression757
