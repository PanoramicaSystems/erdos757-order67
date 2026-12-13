import Incidence
import Numerics
/- Restoration and the last-leaf injection for High §6.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review
variable {P R B : System ℝ}

def LargeInput : Prop :=
  ∀ H : System ℝ, Admissible H → Connected H → slack H = 1 →
    28 ≤ (verts H).card → (verts H).card ≤ 60 →
    ∀ p ∈ verts H, ∀ q ∈ verts H, Incomp H p q → p ∈ clean H ∨ q ∈ clean H

def Bridge (P R : System ℝ) : Prop :=
  ∃ p ∈ verts P, ∃ q ∈ verts P,
    (∃ e ∈ R, e ∉ P ∧ p ∈ e) ∧ (∃ e ∈ R, e ∉ P ∧ q ∈ e) ∧
    ∀ T : Finset ℝ, p ∈ T → q ∈ T →
    ∃ S : Finset ℝ, S.card ≤ 2 ∧ IsTransversal R (S ∪ T)

theorem bridge_of_expansion {a b c d e f x p q : ℝ}
    (hp : p ∈ verts P) (hq : q ∈ verts P) (hx : x ∉ verts P)
    (hr : R = {{a,b,c},{d,e,f},{x,a,d},{x,b,e},{x,c,p},{x,f,q}}) :
    Bridge P R := by
  subst R
  refine ⟨p,hp,q,hq,⟨{x,c,p},by simp,fresh_notMem hx (by simp),by simp⟩,
    ⟨{x,f,q},by simp,fresh_notMem hx (by simp),by simp⟩,?_⟩
  intro T hpt hqt
  refine ⟨{a,e},?_,?_⟩
  · have := Finset.card_insert_le a ({e} : Finset ℝ)
    simpa using this
  intro A hA
  simp only [Finset.mem_insert,Finset.mem_singleton] at hA
  rcases hA with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨a,by simp⟩
  · exact ⟨e,by simp⟩
  · exact ⟨a,by simp⟩
  · exact ⟨e,by simp⟩
  · exact ⟨p,by simp [hpt]⟩
  · exact ⟨q,by simp [hqt]⟩

theorem last_leaf (hl : LargeInput) (br : Bridge P R) (sub : P ⊆ B)
    (a : Admissible B) (c : Connected B) (hb : slack B = 1)
    (lo : 28 ≤ (verts B).card) (hi : (verts B).card ≤ 60)
    (ht : tau (B ∪ R) = tau B + 3) :
    ∃ z ∈ verts P, z ∈ clean B ∧ ∃ e ∈ R, e ∉ P ∧ z ∈ e := by
  obtain ⟨p,hp,q,hq,he,hf,cover⟩ := br
  have ip : Incomp B p q := by
    intro T hT h
    obtain ⟨S,hs,hs'⟩ := cover T h.1 h.2
    have hB : IsTransversal B (S ∪ T) := isTransversal_mono Finset.subset_union_right hT.1
    have ht' := tau_le_card (transversal_union hB hs')
    rw [Finset.union_self] at ht'
    have hm := Finset.card_union_le S T
    rw [hT.2] at hm
    omega
  rcases hl B a c hb lo hi p (verts_mono sub hp) q (verts_mono sub hq) ip with h|h
  · exact ⟨p,hp,h,he⟩
  · exact ⟨q,hq,h,hf⟩

variable {ι : Type*} [DecidableEq ι]
noncomputable def grow (P : System ℝ) (A : Finset ι) (r : ι → System ℝ) :=
  P ∪ A.biUnion r

def Restored (P : System ℝ) (A : Finset ι) (r : ι → System ℝ) : Prop :=
  ∀ S ⊆ A, Admissible (grow P S r) ∧ Connected (grow P S r) ∧ slack (grow P S r) = 1 ∧
    (verts (grow P S r)).card = (verts P).card + 7*S.card ∧
    tau (grow P S r) = tau P + 3*S.card

theorem charge {A : Finset ι} {r : ι → System ℝ} (hl : LargeInput)
    (ap : Admissible P) (cp : Connected P) (bp : slack P = 1)
    (br : ∀ i ∈ A, Bridge P (r i)) (hr : Restored P A r)
    (lo : 35 ≤ (verts P).card + 7*A.card)
    (hi : (verts P).card + 7*A.card ≤ 67) : A.card ≤ (clean P).card := by
  classical
  have get : ∀ i ∈ A, ∃ z ∈ verts P, z ∈ clean (grow P (A.erase i) r) ∧
      ∃ e ∈ r i, e ∉ P ∧ z ∈ e := by
    intro i h
    obtain ⟨a,c,b,v,t⟩ := hr _ (Finset.erase_subset i A)
    have t' := (hr A (Finset.Subset.refl _)).2.2.2.2
    have hv := Finset.card_erase_add_one h
    have hu : grow P (A.erase i) r ∪ r i = grow P A r := by
      unfold grow
      rw [Finset.union_assoc,Finset.union_comm ((A.erase i).biUnion r),
        ← Finset.biUnion_insert,Finset.insert_erase h]
    exact last_leaf hl (br i h) Finset.subset_union_left a c b
      (by omega) (by omega) (by rw [hu]; omega)
  choose! z hz hleaf using get
  apply Finset.card_le_card_of_injOn z
  · intro i hi
    exact clean_hereditary ap cp bp.le (not_single ap.ha bp)
      Finset.subset_union_left (hz i hi) (hleaf i hi).1
  intro i hi j hj heq
  by_contra hn
  obtain ⟨e,he,hnp,hze⟩ := (hleaf j hj).2
  obtain ⟨f,hf,hzf⟩ := in_verts_iff.mp (hz i hi)
  have se : e ∈ grow P (A.erase i) r := Finset.mem_union.mpr (Or.inr
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨Ne.symm hn,hj⟩,he⟩))
  have sf : f ∈ grow P (A.erase i) r := Finset.mem_union.mpr (Or.inl hf)
  have hd := (Finset.mem_filter.mp (hleaf i hi).1).2.1
  have eq := leaf_only hd sf hzf se (heq.symm ▸ hze)
  exact hnp (eq.symm ▸ hf)

noncomputable def assigned {β : Type*} (S : Finset β) (f : β → ι) (i : ι) :=
  (S.filter fun b => f b = i).card

/-- A centre can serve two assigned singles. Centres incident with tens
    cannot receive any. Each ten must reserve at least two distinct centres. -/
theorem count_assignments {β : Type*} (I D : Finset ι) (S : Finset β) (f : β → ι)
    (hm : Set.MapsTo f ↑S ↑I) (hD : D ⊆ I)
    (h0 : ∀ i ∈ D, assigned S f i = 0)
    (h2 : ∀ i ∈ I, assigned S f i ≤ 2) :
    S.card + D.card ≤ I.card + (I.filter (fun i => assigned S f i = 2)).card := by
  have hsum : (∑ i ∈ I, (assigned S f i + if i ∈ D then 1 else 0)) ≤
      ∑ i ∈ I, (1 + if assigned S f i = 2 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hd : i ∈ D
    · rw [ite_eq_left hd,h0 i hd]
      omega
    · have := h2 i hi
      rw [ite_eq_right hd]
      split <;> omega
  have hcard : S.card = ∑ i ∈ I, assigned S f i := Finset.card_eq_sum_card_fiberwise hm
  have hd : I.filter (· ∈ D) = D := by
    ext i
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨hD h,h⟩⟩
  rw [Finset.sum_add_distrib,← hcard,← Finset.sum_filter,hd,Finset.sum_const,
    Finset.sum_add_distrib,← Finset.sum_filter, Finset.sum_const,Finset.sum_const] at hsum
  simpa using hsum

def WeightBound (P : System ℝ) : Prop :=
    Num.w (verts P).card P.card + 11*(clean P).card ≤ 56 ∧
    ∀ q : ℤ, Num.w (verts P).card P.card + 11*q = 67 →
      28 ≤ ((verts P).card : ℤ) + 7*(q-1)

theorem finish_charges {A : Finset ι} {r : ι → System ℝ}
    (hl : LargeInput) (a : Admissible P) (c : Connected P) (hb : slack P = 1)
    (hw : WeightBound P) (s u j : ℕ)
    (hn : (verts P).card + 3*s + 10*u + j = 67)
    (hm : P.card + s + 7*u + 4*j = 65)
    (hcount : s + 2*u ≤ j + A.card)
    (hi : (verts P).card + 7*A.card ≤ 67)
    (br : ∀ i ∈ A, Bridge P (r i)) (hr : Restored P A r) : False := by
  have h := Num.weight (np := (verts P).card) (mp := P.card) (s₀ := s)
    (u := u) (j := j) (n := 67) (m := 65) (by omega) (by omega)
  have h67 : Num.w 67 65 = 67 := by unfold Num.w; norm_num
  rw [h67] at h
  have hlower := hw.2 _ h.symm
  have hc := charge hl a c hb br hr (by omega) hi
  have := hw.1
  omega

#check @charge
#print axioms charge
#print axioms count_assignments
#check @finish_charges
#print axioms finish_charges
end PA757.Review
