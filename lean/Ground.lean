import Plain
/- Each of the four surviving exterior positions is distinct. Adapted from FourCandidate.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

open PA757.Cycles
structure Ground (H K R : sys) (u v w i a j b : ℝ) (M : ℕ) : Prop extends
  Stripped H K R u v w {v,i,a} {w,j,b} M

theorem Ground.ends (h : Ground H K R u v w i a j b M) :
    anchors R (remark K R 0) = {i,a,j,b} := trim_ends h.arms.allowed.inA h.cut h.gone
theorem Ground.residue (h : Ground H K R u v w i a j b M) :
    ColdSet R (remark K R 0) {i,a,j,b} := by rw [← h.ends];exact h.shed.toColdSet
theorem Ground.sub (h : Ground H K R u v w i a j b M) :
    ({i,a,j,b}:link) ⊆ verts R := h.residue.sub

namespace Plain
variable (h : Plain H M x u v w)
include h

theorem prepare : ∃ R i a j b, Ground H (del H {x}) R u v w i a j b M := by
  have k := h.stems
  have := k.size
  have := h.min.m
  have := h.min.v
  have := k.price
  obtain ⟨i,a,j,b,c⟩ := trim_cut h.min.prior k.allowed k.free (by omega) (by omega)
    k.edge k.dv k.da k.db
  exact ⟨_,i,a,j,b,⟨k,c,by simp,by simp,h.min.light.shed h.min.prior k.allowed k.free
    (by omega) (by omega) (by omega) c (by simp) k.dv⟩⟩

theorem apart (s : Ground H (del H {x}) R u v w i a j b M)
    (ht : t ∈ ({i,a} : link)) (ht' : t ∈ ({j,b} : link)) : False := by
  have hl := s.cut.edges.2.1
  have hr := s.cut.edges.2.2
  have htR : t ∈ verts R := s.sub (by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht ⊢
    tauto)
  have hg : t ∉ ({u,v,w} : link) := by
    rw [← s.gone]
    exact fun ht => (Finset.mem_sdiff.mp ht).2 htR
  have h₁ : ({v,i,a} : link) ∈ del H {x} \ R := by rw [s.cut.lost]; simp
  have h₂ : ({w,j,b} : link) ∈ del H {x} \ R := by rw [s.cut.lost]; simp
  have hd := two_le_deg h₁ h₂ (Finset.mem_insert_of_mem ht)
    (Finset.mem_insert_of_mem ht') s.cut.distinct.2.2
  have d₁ := one_le_deg htR
  have d₂ := deg_split s.cut.sub.1 t
  have d₃ := deg_mono (del_subset H {x}) t
  have d₄ := h.min.a.subcubic t
  have dt : deg H t = 3 := by omega
  have hv := neighbor_loss h.min.a.inA.1
    (inc (del_subset H {x} hl) (Finset.mem_insert_of_mem ht) (by simp) (unequal_deg dt h.dv))
  have hw := neighbor_loss h.min.a.inA.1
    (inc (del_subset H {x} hr) (Finset.mem_insert_of_mem ht') (by simp) (unequal_deg dt h.dw))
  have he := mem_del_of_not_mem h.base hg
  have nv := h.dv
  have nw := h.dw
  have hs := h.min.separateLeaves dt he he (by simp) (by simp)
    (triple_ne h.min.a.inA.1 h.base).2.2 (by omega) (by omega)
  exact Finset.disjoint_left.mp hs (show u ∈ _ by simp) (by simp)


theorem distinct (s : Ground H (del H {x}) R u v w i a j b M) : D4 i a j b := by
  obtain ⟨_,_,ia⟩ := triple_ne s.arms.allowed.inA.1 s.cut.edges.2.1
  obtain ⟨_,_,jb⟩ := triple_ne s.arms.allowed.inA.1 s.cut.edges.2.2
  have n : ∀ {y z}, y ∈ ({i,a} : link) → z ∈ ({j,b} : link) → y ≠ z :=
    fun {_ _} hy hz he => h.apart s hy (he.symm ▸ hz)
  exact ⟨ia,n (by simp) (by simp),n (by simp) (by simp),n (by simp) (by simp),
    n (by simp) (by simp),jb⟩


theorem four (s : Ground H (del H {x}) R u v w i a j b M) :
    ({i,a,j,b}:link).card = 4 := by
  obtain ⟨ia,ij,ib,aj,ab,jb⟩ := h.distinct s
  exact Finset.card_eq_four.mpr ⟨i,a,j,b,ia,ij,ib,aj,ab,jb,rfl⟩

end Plain
#print axioms Plain.four
end PA757.Review.Psi
