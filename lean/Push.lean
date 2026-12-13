import CutAdded
/- A legal addition on three unavailable positions would trigger the main reduction.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

theorem increased (a : InA (insert e F)) (cold : ∀ x ∈ e, ¬ Available F x) :
    tau (insert e F) = tau F + 1 := by
  refine le_antisymm ?_ (insert_cold a cold)
  obtain ⟨x,hx⟩ := a.edges_nonempty e (Finset.mem_insert_self _ _)
  obtain ⟨T,ht,_⟩ := exists_tauSet (a.mono (Finset.subset_insert e F)).edges_nonempty
  have ht' : IsTransversal (insert e F) (insert x T) := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|h
    · exact ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_insert_self _ _⟩⟩
    exact isTransversal_mono (Finset.subset_insert _ _) ht.1 f h
  exact (tau_le_card ht').trans ((Finset.card_insert_le _ _).trans (by rw [ht.2]))

theorem Stripped.no_insert (h : Stripped H K F v a b f g M)
    (new : e ∉ F) (al : Allowed (insert e F)) (hv : verts (insert e F) = verts F)
    (s : Sufficient (insert e F) m) (w : weight (insert e F) m ≤ 3)
    (hz : z ∈ e) (mz : 0 < m z) (ce : ∀ x ∈ e, ¬ Available F x)
    (co : ∀ x, 0 < m x → x ∉ e → ¬ Available F x) : False := by
  have size := h.count
  have n := h.nv
  have t := h.nt
  have vl := h.cost_bound
  rw [cost_eq,h.shed.w] at vl
  have rise := increased al.inA ce
  have pr : val (insert e F) ≤ val H - 1 := by
    have := J_insert F e
    have := al.inA.1.card3 e (Finset.mem_insert_self _ _)
    rw [val_eq F] at vl
    rw [val_eq,hv,Finset.card_insert_of_notMem new,rise]
    omega
  have cost' : cost (insert e F) m ≤ 69 := by
    have := h.arms.h.v
    rw [cost_eq]
    omega
  have small : (insert e F).card < M := by
    have := h.arms.h.m
    rw [Finset.card_insert_of_notMem new]
    omega
  have cf := cut_added h.arms.h.prior h.arms.h.light al s small cost' hz mz co rise
  exact h.arms.h.down (T:=insert e F) ⟨al,cf,by rw [hv];exact n,
    by rw [Finset.card_insert_of_notMem new];omega,by omega,pr⟩
    (fun ve w test => test.exclude _ (h.arms.at21 ve) (.push h.cut h.af h.bg h.shed new hv w))

#print axioms Stripped.no_insert
end PA757.Review.Psi
