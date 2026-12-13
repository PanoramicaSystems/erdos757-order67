import DualFirm
/- Opposite deletion fixes the degrees of all surviving terminals.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

namespace Facing
variable (h : Facing H M v a b c d)
include h

theorem lx (sh : Share H a x) (xv : x ≠ v) : deg H x = 3 ∧ ¬ Share H c x := by
  by_cases xa : x = a
  · subst x
    exact ⟨h.da, fun g => h.sep g.symm⟩
  have xc : x ≠ c := fun eq => h.sep (eq ▸ sh)
  have hK : x ∈ verts (del H {c}) := by rw [h.h.after_one];exact Finset.mem_erase.mpr ⟨xc,sh.symm.mem⟩
  have hR := h.tip.live hK xa xv
  have := one_le_deg hR
  have := h.good.2 x
  obtain ⟨e,he,ae,xe⟩ := sh
  have ek : e ∈ del H {c} := Finset.mem_filter.mpr ⟨he,Finset.disjoint_singleton_right.mpr (h.noac _ he ae)⟩
  have eq := Cross.incident_deg h.tip.allowed.inA ek ae xe (Ne.symm xa)
  rw [← h.tip.eq] at eq
  have := deg_mono (del_subset H {c}) x
  have := h.h.a.subcubic x
  refine ⟨by omega,?_⟩
  rintro ⟨f,hf,cf,xf⟩
  have := Cross.incident_deg h.h.a.inA hf cf xf xc.symm
  omega

theorem left : Facing H M v b a c d := by
  obtain ⟨db,no⟩ := h.lx ⟨_,h.first,by simp,by simp⟩ h.vb.symm
  have e : ({v,b,a}:link) = {v,a,b} := by rw [Finset.pair_comm b a]
  exact ⟨h.h,h.dv,by rw [e];exact h.first,h.second,by rw [e];exact h.ne,db,h.dc,fun k => no k.symm⟩
theorem right : Facing H M v a b d c := h.swap.left.swap
theorem first_or_second (he : e ∈ H) (ve : v ∈ e) :
    e = {v,a,b} ∨ e = {v,c,d} := by
  have k : e ∈ H.filter (v ∈ ·) := Finset.mem_filter.mpr ⟨he,ve⟩
  rw [filter_eq_pair_of_deg_two h.dv h.first h.second (by simp) (by simp) h.ne] at k
  simpa using k

theorem outer (sh : Share H v x) (xv : x ≠ v) : deg H x = 3 ∧
    ∀ y, Share H x y → y ≠ v → deg H y = 3 := by
  obtain ⟨e,he,ve,xe⟩ := sh
  rcases h.first_or_second he ve with rfl|rfl <;>
    simp only [Finset.mem_insert,Finset.mem_singleton,xv,false_or] at xe
  · rcases xe with rfl|rfl
    · exact ⟨h.da,fun _ s n => (h.lx s n).1⟩
    exact ⟨h.left.da,fun _ s n => (h.left.lx s n).1⟩
  rcases xe with rfl|rfl
  · exact ⟨h.dc,fun _ s n => (h.swap.lx s n).1⟩
  exact ⟨h.right.dc,fun _ s n => (h.swap.left.lx s n).1⟩

theorem distinct (hx : x ∈ ({v,a,b}:link)) (xv : x ≠ v)
    (hy : y ∈ ({v,c,d}:link)) (yv : y ≠ v)
    (sx : Share H x z) (sy : Share H y z) : z = v := by
  by_contra nz
  simp only [Finset.mem_insert,Finset.mem_singleton,xv,yv,false_or] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (h.lx sx nz).2 sy
  · exact (h.right.lx sx nz).2 sy
  · exact (h.left.lx sx nz).2 sy
  exact (h.left.right.lx sx nz).2 sy

theorem eligible : Eligible H v := by
  refine ⟨h.tip.sh.symm.mem |> verts_mono h.tip.sub,h.dv.le,?_⟩
  intro e he f hf ne ve vf x xe xv y yf yv z sx sy
  rcases h.first_or_second he ve with rfl|rfl <;> rcases h.first_or_second hf vf with rfl|rfl
  · exact (ne rfl).elim
  · exact h.distinct xe xv yf yv sx sy
  · exact h.distinct yf yv xe xv sy sx
  exact (ne rfl).elim

end Facing

def Exceptional (H : sys) (M : ℕ) (v : ℝ) := ∃ a b c d, Facing H M v a b c d

theorem Exceptional.low (h : Exceptional H M v) : deg H v = 2 := by
  obtain ⟨_,_,_,_,w⟩ := h
  exact w.dv
theorem Exceptional.only (h : Exceptional H M v) (sx : Share H v x)
    (sy : Share H x y) (dy : deg H y = 2) : y = v := by
  obtain ⟨_,_,_,_,w⟩ := h
  by_contra no
  by_cases eq : x = v
  · subst x
    have := (w.outer sy no).1
    omega
  have := (w.outer sx eq).2 _ sy no
  omega
theorem Exceptional.cubic (h : Exceptional H M v) (sx : Share H v x) (nx : x ≠ v) :
    deg H x = 3 := by
  obtain ⟨_,_,_,_,w⟩ := h
  exact (w.outer sx nx).1

#print axioms Facing.eligible
end PA757.Review.Psi
