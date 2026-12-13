import Halves
/- Separate budgets on the two sides of an edge replacement, and
   incompatibilities at the two distinguished points. Local §5.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {R L D B C : sys} {I : link} {i j p q x : ℝ} {b : ℝ → ℕ} {M N : ℕ}

def HasPair (H : sys) := ∃ x ∈ verts H, ∃ y ∈ verts H,
    deg H x ≤ 2 ∧ deg H y ≤ 2 ∧ Incomp H x y

namespace Divided
variable (h : Divided R L D B I i j p q b)
include h

theorem limits (he : Prior M) (l : Light M N) (hm : R.card < M) (hn : R.card < N)
    (hh : cost L (pins (insert p I)) ≤ 172) :
    CutFree D ∧ CutFree B ∧ HasPair D ∧ HasPair B ∧ 25 ≤ val D ∧ 25 ≤ val B := by
  obtain ⟨d,sd,ld,eq,dq,others⟩ := h.d_list
  have dm := Finset.card_le_card (isClosedIn_of_mem_comps h.hd).1
  have bm := Finset.card_le_card (isClosedIn_of_mem_comps h.hb).1
  have := h.card
  have ad := h.allowed.component h.hd
  have ab := h.allowed.component h.hb
  have cd := connected_component h.allowed.inA h.hd
  have cb := connected_component h.allowed.inA h.hb
  have sb := h.sufficient.component h.hb
  have lb := h.low_marks.piece h.hb
  have db : ∀ {x}, x ∈ I → Incomp D q x := fun h0 => h.no_both_d he hm (hh.trans (by decide)) h0
  have bb : ∀ {x}, x ∈ I → Incomp B p x := fun h0 => h.no_both_b he hm (hh.trans (by decide)) h0
  obtain ⟨x,hx,bx⟩ := h.other
  have pb : 0 < restrictMarks B (pins (insert p I)) p := by
    rw [restrictMarks_apply h.inp,pins_pos]; simp
  have xb : 0 < restrictMarks B (pins (insert p I)) x := by
    rw [restrictMarks_apply bx,pins_pos]; simp [hx]
  have priceD := l.leaf he ad sd (by omega) (by omega) h.q_leaf
  have priceB := l.incomp_cost he ab sb (by omega) (by omega) h.inp bx pb xb (bb hx)
  have cost0 := he.two_budget h.allowed h.sufficient (by omega) h.hd h.hb h.distinct
  rw [cost_restrict] at priceB
  have cfD := l.hub he ad cd sd ld (by omega) (by omega) (.inl (by omega)) h.inq dq
    (fun z hz dz ne => db (others _ hz dz ne))
  have cfB : CutFree B := by
    apply l.hub he ab cb sb lb (by omega) (by omega)
      (.inl (by rw [cost_restrict]; omega)) h.inp pb
    intro z hz dz ne
    rw [restrictMarks_apply hz,pins_pos] at dz
    exact bb ((Finset.mem_insert.mp dz).resolve_left ne)
  have id := db h.left
  refine ⟨cfD,cfB,⟨q,h.inq,i,h.iq,by rw [h.q_leaf]; decide,
    h.low_for h.hd (Finset.mem_insert_of_mem h.left),id⟩,
    ⟨p,h.inp,x,bx,lb _ h.inp pb,lb _ bx xb,bb hx⟩,?_,?_⟩
  · by_contra! hv
    exact (l D ad cfD (by omega) (by omega) (by omega)).1 _ h.q_leaf
  · by_contra! hv
    exact (l B ab cfB (by omega) (by omega) (by omega)).2 _ h.inp _ bx (bb hx)

end Divided

theorem shift_mark {H : sys} (s : Sufficient H (pins I))
    (edge : ({i,j,q}:link) ∈ H) (_hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j)
    (out : q ∉ I) : Sufficient H (pins (insert q (I.erase i))) := by
  have sub : I ⊆ verts H := by
    intro z hz
    by_contra hv
    exact (pins_zero.mp (s.1 z hv)) hz
  refine ⟨fun z hz => pins_zero.mpr (fun h => hz ?_),?_⟩
  · rcases Finset.mem_insert.mp h with rfl|h
    · exact mem_verts_of_mem edge (by simp)
    exact sub (Finset.mem_of_mem_erase h)
  intro A ha ne
  by_cases hd : ({i,j,q}:link) ∈ A
  · exact Finset.one_lt_card.mpr
      ⟨q,Finset.mem_filter.mpr ⟨mem_verts_of_mem hd (by simp),.inl (pins_pos.mpr (by simp))⟩,
       j,Finset.mem_filter.mpr ⟨mem_verts_of_mem hd (by simp),.inl (pins_pos.mpr
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ij.symm,hj⟩)))⟩,
       fun eq => out (eq.symm ▸ hj)⟩
  apply (s.2 _ ha ne).trans (Finset.card_le_card ?_)
  intro z hz
  obtain ⟨zv,v⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨zv,v.elim ?_ Or.inr⟩
  intro hx
  by_cases h : z = i
  · exact .inr (mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨edge,hd⟩) (by simp [h]))
  exact .inl (pins_pos.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h,pins_pos.mp hx⟩)))

namespace Change
variable (h : Change R L I i j p q b)
include h

theorem leaf_out : q ∉ insert p I := by
  intro hh
  rcases Finset.mem_insert.mp hh with eq|hx
  · exact h.different eq.symm
  exact h.away hx rfl

theorem shifted :
    Sufficient L (pins (insert q ((insert p I).erase i))) ∧
    weight L (pins (insert q ((insert p I).erase i))) = I.card + 1 ∧
    cost L (pins (insert q ((insert p I).erase i))) ≤ cost R b - 495 + 45*((I.card:ℤ)-3) := by
  have hv := h.leaf_out
  have hi : i ∈ insert p I := Finset.mem_insert_of_mem h.left
  have hh := shift_mark h.sufficient h.edge hi (Finset.mem_insert_of_mem h.right) h.ne.1 hv
  have v : insert q ((insert p I).erase i) ⊆ verts L :=
    Finset.insert_subset_iff.mpr ⟨mem_verts_of_mem h.edge (by simp),(Finset.erase_subset _ _).trans h.sub⟩
  have eq : weight L (pins (insert q ((insert p I).erase i))) = I.card + 1 := by
    rw [pins_card,Finset.inter_eq_right.mpr v,
      Finset.card_insert_of_notMem (fun he => hv (Finset.mem_of_mem_erase he)),
      Finset.card_erase_add_one hi,Finset.card_insert_of_notMem h.outside]
  have := h.cost_bound
  rw [cost_eq,h.weight_eq] at this
  exact ⟨hh,eq,by rw [cost_eq,eq]; exact this⟩

theorem keep_pq : ∃ T, IsTauSet L T ∧ p ∈ T ∧ q ∈ T := by
  obtain ⟨T,ht,_⟩ := exists_tauSet h.residue.a.inA.edges_nonempty
  have hp := h.forced ht
  have hit : IsTransversal L (insert q T) := by
    intro e he
    by_cases eq : e = {i,j,q}
    · exact ⟨q,Finset.mem_inter.mpr ⟨by simp [eq],by simp⟩⟩
    exact isTransversal_mono (Finset.subset_insert _ _) ht.1 _
      (Finset.mem_of_mem_erase (h.fromR he eq))
  exact ⟨_,⟨hit,le_antisymm ((Finset.card_insert_le _ _).trans (by rw [ht.2,h.tau_eq]))
    (tau_le_card hit)⟩,Finset.mem_insert_of_mem hp,Finset.mem_insert_self _ _⟩

end Change
#print axioms Divided.limits
#print axioms Change.shifted
end PA757.Review.Psi
