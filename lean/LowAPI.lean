module

public import AnchorAPI

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
The simultaneous small-excess induction and some direct consequences.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H : System α} {M L : ℕ} {x y z p q : α}

/-- Assertions at one order, on one system, in the small-excess induction. -/
structure LowOne (H : System α) (M : ℕ) : Prop where
  noLeaf : U H ≤ 0 → ∀ x, deg H x ≠ 1
  pair : U H ≤ 0 → ∀ {x y}, x ∈ verts H → y ∈ verts H → CanPrescribe H {x,y}
  nonleafPair : U H ≤ 1 → ∀ {x y}, 2 ≤ deg H x → 2 ≤ deg H y → ¬ Incomp H x y
  corner : U H ≤ 1 → ∀ {e}, e ∈ H → ∀ {x y}, x ∈ e → y ∈ e → x ≠ y →
    deg H x = 1 → deg H y = 2
  separated : U H ≤ 1 → ∀ {e f}, e ∈ H → f ∈ H → e ≠ f →
    ∀ {x y}, x ∈ e → y ∈ f → deg H x = 1 → deg H y = 1 → Disjoint e f
  outside : U H ≤ 1 → H.card + 3 ≤ M → ∀ {x y}, x ∈ verts H → y ∈ verts H →
    Incomp H x y → x ≠ y ∧ ∃ e ∈ H, x ∈ e ∧ y ∈ e ∧ (deg H x = 1 ∨ deg H y = 1)

/-- Simultaneous induction hypothesis through orders strictly below L. -/
def Low (α : Type*) [DecidableEq α] (M L : ℕ) : Prop :=
  ∀ {H : System α}, Allowed H → CutFree H → H.card < L → LowOne H M

theorem prescribe_pair_iff :
    CanPrescribe H {x,y} ↔ ¬ Incomp H x y := by
  unfold CanPrescribe Incomp
  push Not
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]

theorem prescribe_singleton_iff :
    CanPrescribe H {x} ↔ Available H x := by
  simp only [CanPrescribe, Available, Finset.singleton_subset_iff]

omit [DecidableEq α] in
theorem adj_iff_incident :
    (adjGraph H).Adj x y ↔ x ≠ y ∧ ∃ e ∈ H, x ∈ e ∧ y ∈ e := by
  simp only [adjGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h|⟨e, he, a, b⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, e, he, b, a⟩
  · exact fun h => ⟨h.1, Or.inl h.2⟩

theorem LowOne.noFork (h : LowOne H M) (hu : U H ≤ 1) (hm : H.card + 3 ≤ M)
    (hz : z ∈ verts H) (hp : p ∈ verts H) (hq : q ∈ verts H)
    (hne : p ≠ q) (hn : ¬ (adjGraph H).Adj p q) (ip : Incomp H z p)
    (iq : Incomp H z q) : False := by
  obtain ⟨_, e, he, hze, hpe, h₁⟩ := h.outside hu hm hz hp ip
  obtain ⟨_, f, hf, hzf, hqf, h₂⟩ := h.outside hu hm hz hq iq
  by_cases hef : e = f
  · subst f
    exact hn (adj_iff_incident.mpr ⟨hne, e, he, hpe, hqf⟩)
  have hs : ∀ {a b}, a ∈ e → b ∈ f → deg H a = 1 → deg H b = 1 → False :=
    fun ha hb da db => Finset.disjoint_left.mp (h.separated hu he hf hef ha hb da db) hze hzf
  rcases h₁ with d|d <;> rcases h₂ with d'|d'
  · exact hs hze hzf d d'
  · exact hs hze hqf d d'
  · exact hs hpe hzf d d'
  · exact hs hpe hqf d d'

theorem LowOne.noTriangle (h : LowOne H M) (hu : U H ≤ 1) (hm : H.card + 3 ≤ M)
    (hz : z ∈ verts H) (hp : p ∈ verts H) (hq : q ∈ verts H)
    (ip : Incomp H z p) (iq : Incomp H z q) (ipq : Incomp H p q) : False := by
  obtain ⟨zp, e, he, hze, hpe, h₁⟩ := h.outside hu hm hz hp ip
  obtain ⟨zq, f, hf, hzf, hqf, h₂⟩ := h.outside hu hm hz hq iq
  obtain ⟨pq, g, hg, hpg, hqg, h₃⟩ := h.outside hu hm hp hq ipq
  have d₁ := h.corner hu he hze hpe zp
  have d₂ := h.corner hu hf hzf hqf zq
  have d₃ := h.corner hu hg hpg hqg pq
  omega

end PA757
