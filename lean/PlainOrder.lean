import Ground
/- Exclude the four independent positions, then orient as in FourCandidate.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

namespace Ground
variable (h : Ground H K R u v w i a j b M)
include h
theorem forbidden (g : Marks R {i,a,j,b}) (h4 : ({i,a,j,b}:link).card = 4)
    {x y z : ℝ} (hx : x ∈ ({i,a,j,b}:link)) (hy : y ∈ ({i,a,j,b}:link))
    (hz : z ∈ ({i,a,j,b}:link)) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ¬ F7Free (insert {x,y,z} R) := by
  intro hf
  have sub := Finset.insert_subset_iff.mpr ⟨hx,Finset.insert_subset_iff.mpr
    ⟨hy,Finset.singleton_subset_iff.mpr hz⟩⟩
  obtain ⟨p,q,hq,_,k⟩ := h.residue.fourth g h4 sub
    (Finset.card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩) hf
  refine h.no_insert k.new k.allowed k.v k.sufficient ?_ k.first
    (pins_pos.mpr (by simp)) (fun _ ht => h.residue.cold _ (sub ht)) ?_
  · rw [pins_card]
    exact (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Finset.card_pair k.diff]; decide)
  intro l hl nl
  rcases Finset.mem_insert.mp (pins_pos.mp hl) with rfl|hl
  · exact (nl k.first).elim
  exact h.residue.cold l (Finset.mem_singleton.mp hl ▸ hq)

theorem adjacent (h4 : ({i,a,j,b}:link).card = 4) :
    ∃ r ∈ ({i,a,j,b}:link), ∃ s ∈ ({i,a,j,b}:link), ∃ p, ({r,s,p}:link) ∈ R := by
  by_contra hn
  have g : Marks R {i,a,j,b} := by
    refine ⟨h.allowed.inA.1,h.allowed.subcubic,h.residue.low,?_⟩
    intro x hx y hy xy adj
    obtain ⟨_,e,he,ex,ey⟩ := adj_iff_incident.mp adj
    obtain ⟨p,-,-,rfl⟩ := exists_third h.allowed.inA.1 he ex ey xy
    exact hn ⟨x,hx,y,hy,p,he⟩
  have := h.arms.h.m
  have := h.count
  have := h.arms.h.v
  have := h.cost_bound
  exact h.residue.no_block g h.arms.h.prior (by omega) h4 (by omega)
    (g.block h.allowed.inA.2 h4 (h.forbidden g h4))

theorem permute {i' a' j' b' : ℝ} (hi : ({i',a'} : link) = {i,a}) (hj : ({j',b'} : link) = {j,b}) :
    Ground H K R u v w i' a' j' b' M := by
  exact ⟨h.arms,by rw [hi,hj];exact h.cut,by simp,by simp,h.shed⟩

theorem across (hr : r ∈ ({i,a,j,b} : link)) (hs : s ∈ ({i,a,j,b} : link))
    (he : ({r,s,p} : link) ∈ R) :
    (r ∈ ({i,a} : link) ∧ s ∈ ({j,b} : link)) ∨
    (s ∈ ({i,a} : link) ∧ r ∈ ({j,b} : link)) := by
  have hd := triple_ne (h.arms.allowed.mono h.cut.sub.1).inA.1 he
  have n : ∀ {e}, e ∈ K \ R → r ∈ e → s ∈ e → False := by
    intro e hh hre hse
    obtain ⟨heK,hn⟩ := Finset.mem_sdiff.mp hh
    have eq := eq_of_two_common h.arms.allowed.inA.1 (h.cut.sub.1 he) heK hd.1
      (by simp) (by simp) hre hse
    exact hn (eq ▸ he)
  have nl : r ∈ ({i,a} : link) → s ∈ ({i,a} : link) → False :=
    fun hr hs => n (e := {v,i,a}) (by rw [h.cut.lost]; simp)
      (Finset.mem_insert_of_mem hr) (Finset.mem_insert_of_mem hs)
  have nr : r ∈ ({j,b} : link) → s ∈ ({j,b} : link) → False :=
    fun hr hs => n (e := {w,j,b}) (by rw [h.cut.lost]; simp)
      (Finset.mem_insert_of_mem hr) (Finset.mem_insert_of_mem hs)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr hs nl nr ⊢
  tauto


private theorem orient (hr : r ∈ ({i,a} : link)) (hs : s ∈ ({j,b} : link))
    (he : ({r,s,p} : link) ∈ R) :
    ∃ i a j b, Ground H K R u v w i a j b M ∧ ({i,j,p} : link) ∈ R := by
  have order : ∀ {m n y : ℝ}, y ∈ ({m,n} : link) → ∃ z, ({y,z} : link) = {m,n} := by
    intro m n y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact ⟨_,rfl⟩
    · exact ⟨_,Finset.pair_comm _ _⟩
  obtain ⟨a',hi⟩ := order hr
  obtain ⟨b',hj⟩ := order hs
  exact ⟨r,a',s,b',h.permute hi hj,he⟩

theorem order (hi : ({i,a,j,b}:link).card = 4) :
    ∃ i a j b p, Ground H K R u v w i a j b M ∧ ({i,j,p} : link) ∈ R := by
  obtain ⟨r,hr,s,hs,p,he⟩ := h.adjacent hi
  have ht : ∃ i a j b, Ground H K R u v w i a j b M ∧ ({i,j,p} : link) ∈ R := by
    rcases h.across hr hs he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact h.orient h₁ h₂ he
    · exact h.orient h₁ h₂ (t12 he)
  obtain ⟨i',a',j',b',hh⟩ := ht
  exact ⟨i',a',j',b',p,hh⟩

end Ground
#print axioms Ground.order
end PA757.Review.Psi
