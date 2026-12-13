import JoinTwo
/- With a single-edge component every demand meets the opposite side. Repeated coordinates are harmless.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q s i j x y z t u w l : ℝ}

theorem Clear.distinct (c : Clear A) (w : W.Nonempty) (s : W ⊆ verts A)
    (hp : p ∈ verts A) (hq : q ∈ verts A) (no : ¬ CanMeet A {W,{p},{q}}) :
    p ≠ q ∧ p ∉ W ∧ q ∉ W := by
  have enough : ∀ u ∈ W, ¬ Incomp A u p → (u = q ∨ p = q) → False := by
    intro u hu hi eq
    obtain ⟨T,hT,h⟩ := prescribe_pair_iff.mpr hi
    have qt : q ∈ T := h (by rcases eq with rfl|rfl <;> simp)
    apply no
    refine ⟨_,hT,?_⟩
    intro f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl|rfl
    · exact ⟨u,Finset.mem_inter.mpr ⟨hu,h (by simp)⟩⟩
    · exact ⟨p,Finset.mem_inter.mpr ⟨by simp,h (by simp)⟩⟩
    exact ⟨q,Finset.mem_inter.mpr ⟨by simp,qt⟩⟩
  obtain ⟨u,hu⟩ := w
  refine ⟨fun eq => enough _ hu (c.2 _ (s hu) _ hp) (.inr eq),?_,
    fun hh => enough _ hh (c.2 _ hq _ hp) (.inl rfl)⟩
  intro h
  obtain ⟨T,hT,ht⟩ := prescribe_pair_iff.mpr (c.2 _ hp _ hq)
  apply no
  refine ⟨_,hT,?_⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact ⟨p,Finset.mem_inter.mpr ⟨h,ht (by simp)⟩⟩
  · exact ⟨p,Finset.mem_inter.mpr ⟨by simp,ht (by simp)⟩⟩
  exact ⟨q,Finset.mem_inter.mpr ⟨by simp,ht (by simp)⟩⟩

variable {o : link}

namespace TwoView
variable (r : TwoView H K F D A B M x m)
include r

theorem not_double (one : A.card = 1) (he : e ∈ D) : ¬ DoubleIn A e := by
  rintro ⟨u,hu,v,hv,ua,va,ne⟩
  obtain ⟨w,eq⟩ := Finset.card_eq_one.mp one
  rw [eq,verts_singleton] at ua va
  exact r.no_share he hu hv (adj_iff_incident.mpr ⟨ne,w,by rw [eq];simp,ua,va⟩)

theorem covers_all (one : A.card = 1) : FullContact F D B := by
  intro e he
  by_contra no
  exact r.not_double one he (r.first he no).1

theorem deny_triple (h : Quad D e f g o) (nb : B ∈ meetingPieces F o)
    (s : W ⊆ e) (pf : p ∈ f) (qg : q ∈ g) : ¬ CanMeet A {W,{p},{q}} := by
  intro ok
  obtain ⟨T,ht,hits⟩ := weak_three pf qg ok
  have left : CanMeet A {e,f,g} := by
    refine ⟨_,ht,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · obtain ⟨u,hu⟩ := hits W (by simp)
      exact ⟨u,Finset.inter_subset_inter_right s hu⟩
    exact hits _ (Finset.mem_insert_of_mem hi)
  have right : CanMeet B {o} := by
    obtain ⟨z,zo,zb⟩ := met_point nb
    obtain ⟨U,hU,zu⟩ := r.swap.av z zb
    exact ⟨_,hU,fun i hi => by rw [Finset.mem_singleton.mp hi];exact ⟨z,Finset.mem_inter.mpr ⟨zo,zu⟩⟩⟩
  exact r.bad (demand_mono (r.s.meet left right) h.split)
end TwoView
#print axioms TwoView.deny_triple
end PA757.Review.Psi
