import ArcRest
/- Deleting the preceding label. It has no exceptional neighbour, so no old selection is lost.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys} {x y z w u v a b c d p q r t : ℝ} {e f g T : link}
namespace Gap
variable (j : Gap H x y z)
include j

theorem at_p : ∃ a, {j.L.p,j.L.h,a} ∈ room H x y z ∧ Outer H j.L.p j.L.h a := by
  obtain ⟨a,he,da⟩ := j.ph
  exact ⟨a,he,rmSub _ _ _ _ he,j.L.dp,j.L.outside.db,da⟩

theorem pack_rest : J H ≤ J j.rest := by
  obtain ⟨T,ht,sz⟩ := best H
  obtain ⟨_,_,o⟩ := j.at_p
  have live : T ⊆ verts j.rest := by
    intro t ht'
    have h := ht.yes _ ht'
    obtain ⟨e,he,te⟩ := in_verts_iff.mp (j.keeps h)
    by_cases ep : j.L.p ∈ e
    · exact (j.s.not_eligible (o.never j.s ⟨_,rmSub _ _ _ _ he,ep,te⟩) h).elim
    exact mem_verts_of_mem (mem_del_of_not_mem he ep) te
  have sub : j.rest ⊆ H := (del_subset _ _).trans (rmSub H x y z)
  have k := ht.restrict sub
  rw [Finset.inter_eq_left.mpr live] at k
  exact sz ▸ k.le

theorem lost_count :
    weight j.rest j.nextMarks + j.gone.card ≤ 2 + 2*deg (room H x y z) j.L.p := by
  let R := room H x y z
  let V := verts R \ verts j.rest
  let Q : link := {j.L.p,j.L.h}
  let c := fun t => j.L.marks t + deg R t
  have ph := unequal_deg j.L.dp j.L.outside.db
  have nv : V.card = 1 + j.gone.card := removed_count (Finset.singleton_subset_iff.mpr j.old4.2.2.1)
  have sub : Q ⊆ V := Finset.insert_subset_iff.mpr
    ⟨removed_subset (Finset.singleton_subset_iff.mpr j.old4.2.2.1) (by simp),
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp j.lostH).1⟩
  have nq : Q.card = 2 := Finset.card_pair ph
  have nx : (V \ Q).card ≤ ∑ t ∈ V \ Q, c t := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun t ht => (one_le_deg
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ht).1).1).trans (Nat.le_add_left _ _))
  have count := Finset.card_sdiff_add_card_eq_card sub
  have sum := Finset.sum_sdiff sub (f:=c)
  have total := weight_remark_balance j.allowed.inA (del_subset R {j.L.p}) j.L.marks
  rw [j.weightEq,single_loss_eq] at total
  have valQ : (∑ t ∈ Q, c t) = j.L.marks j.L.p + deg R j.L.p + (j.L.marks j.L.h + 1) := by
    rw [Finset.sum_pair ph]
    simp only [c,R,j.leafH]
  have hp := j.L.marked.mpr j.marks4.2.2.1
  have hh := j.L.marked.mpr j.marks4.2.2.2
  change weight j.rest j.nextMarks + (∑ t ∈ V, c t) = 4 + 3*deg R j.L.p at total
  change weight j.rest j.nextMarks + j.gone.card ≤ 2 + 2*deg R j.L.p
  omega

theorem rest_margin : j.rest.card + 8 ≤ j.s.M := by
  have := j.margin
  have := Finset.card_lt_card (del_strict j.old4.2.2.1)
  unfold rest
  omega

theorem rest_low : LowMarks j.rest j.nextMarks :=
  j.low.remarkable j.allowed (del_subset _ _)

theorem rest_price :
    cost j.rest j.nextMarks + 207*(j.gone.card:ℤ) + 45*deg (room H x y z) j.L.p ≤ val H + 711 := by
  have n := card_verts_eq_del (Finset.singleton_subset_iff.mpr j.old4.2.2.1)
  rw [Finset.card_singleton] at n
  have m := card_eq_card_del_add_deg (room H x y z) j.L.p
  have t := (available_iff j.allowed.inA).mp j.pGood
  have := j.n_eq
  have := j.m_small
  have := j.dropZ.tau_eq
  have := j.tau_eq
  have := j.pack_rest
  have := j.lost_count
  rw [val_eq]
  unfold cost
  unfold rest gone at *
  omega

end Gap

#print axioms Gap.rest_price
end PA757.Review.Psi.Rings

