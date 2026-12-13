import TwoLive
/- Account for unused units of two different marks after splitting.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G W : sys} {T X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

open PA757.Four

theorem lift_smaller {m' : ℝ → ℕ} (sp : Splits H m F) (use : UsesMarks H m' D) :
    UsesMarks F (remark H F m') (D ∪ (H \ F)) := by
  refine ⟨by rw [verts_union,sp.verts_eq];exact
    Finset.union_subset use.onVerts (verts_mono Finset.sdiff_subset),?_⟩
  intro x hx
  rw [remark_apply hx]
  have hm := use.count x (verts_mono sp.sub hx)
  unfold deg at *
  rw [Finset.filter_union]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right hm _)

theorem save_mark {m' : ℝ → ℕ} (le : ∀ x ∈ verts F, m' x ≤ m x)
    (strict : m' s < m s) (hc : C ∈ touched F W) (hs : s ∈ verts C) :
    marks F W m' < marks F W m := by
  apply Finset.sum_lt_sum
  · intro A ha
    exact Finset.sum_le_sum (fun _ h => le _ (verts_mono (port_sub ha) h))
  exact ⟨C,hc,Finset.sum_lt_sum (fun _ h => le _ (verts_mono (port_sub hc) h)) ⟨s,hs,strict⟩⟩

structure Spare (F W : sys) (m : ℝ → ℕ) (s : ℝ) : Prop where
  vs : s ∈ verts F
  ds : deg F s = 1
  slack : deg W s < m s

theorem Spare.discount (h : Spare F W m s) (r : Failure F m W) :
    ∃ m' : ℝ → ℕ, UsesMarks F m' W ∧ m' s < m s ∧
      (∀ x, m' x ≤ m x) ∧ ∀ x, x ≠ s → m' x = m x := by
  let m' := fun x => if x = s then deg W x else m x
  refine ⟨m',⟨r.used.onVerts,?_⟩,by simpa [m'] using h.slack,?_,fun _ ne => by simp [m',ne]⟩
  · intro x hx
    unfold m'
    split
    · exact le_rfl
    exact r.used.count x hx
  intro x
  by_cases eq : x = s
  · subst x;simpa [m'] using h.slack.le
  simp [m',eq]

theorem Spare.price (h : Spare F W m s) (r : Failure F m W) (l : Light M (M+1))
    (small : ∀ C ∈ comps F, C.card + 2 < M) (two : W.card = 2)
    {k : ℕ} (extra : ∀ m' : ℝ → ℕ, UsesMarks F m' W → (∀ x, x ≠ s → m' x = m x) →
      k ≤ marks F W m') :
    84 + 45*((k:ℤ) - 2) + 25 ≤ cost F m := by
  obtain ⟨d,use,st,le,eq⟩ := h.discount r
  have n := extra d use eq
  obtain ⟨C,hc,ht,_,hw,z,p,q,f⟩ := r.one_piece two
  have v : 84 ≤ val C := by
    by_contra! no
    exact l.simple (r.pcs.a.component hc) (r.pcs.free _ hc) (by have := small C hc;omega)
      (by have := small C hc;omega) (by omega) f
  by_cases cs : s ∈ verts C
  · have := save_mark (fun x _ => le x) st (show C ∈ touched F W by rw [ht];simp) cs
    have g := r.pcs.budget hc
    rw [cost_eq] at g
    omega
  have ge : marks F W d ≤ marks F W m :=
    Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => le _))
  have ha : compOf F s ∈ comps F := mem_comps.mpr ⟨s,h.vs,rfl⟩
  have hv := mem_verts_compOf h.vs
  have ne : C ≠ compOf F s := fun eq => cs (eq.symm ▸ hv)
  have v2 : 25 ≤ val (compOf F s) := by
    by_contra! v
    have := small _ ha
    have ok := l _ (r.pcs.a.component ha) (r.pcs.free _ ha) (by omega) (by omega) (by omega)
    exact ok.1 s ((component_deg ha hv).trans h.ds)
  have g := r.pcs.subset (Finset.insert_subset_iff.mpr ⟨hc,Finset.singleton_subset_iff.mpr ha⟩)
  rw [Finset.sum_pair ne,cost_eq C] at g
  have := cost_comp_ge r.pcs.s ha
  omega

#print axioms Spare.price
end PA757.Review.Psi
