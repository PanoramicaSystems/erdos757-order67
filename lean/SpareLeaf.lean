import SpareCost
/- Two unavailable points in the presence of a spare marked leaf.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

theorem spare_leaf (l : Light M (M+1)) (he : Prior M) (a : Allowed H) (c : Connected H)
    (sf : Sufficient H m) (lm : LowMarks H m) (hm : H.card + 2 < M)
    (hu : u ∈ verts H) (hv : v ∈ verts H) (ne : u ≠ v) (bu : 0 < m u) (bv : 0 < m v)
    (uu : ¬ Available H u) (uv : ¬ Available H v)
    (hs : s ∈ verts H) (bs : 0 < m s) (ds : deg H s = 1) (su : s ≠ u) (sv : s ≠ v)
    (cu : deg H u + m u ≤ 3) (w : 3 ≤ weight H m) (cap : cost H m ≤ 431) :
    deg H u + m v ≤ 2 := by
  by_contra! bad
  let G := del H {u}
  let P := linkDemands H G
  let d := remark H G m
  have du := one_le_deg hu
  have hf : G ⊂ H := del_strict hu
  have hsize := Finset.card_lt_card hf
  have ag := a.mono hf.1
  have sg : Sufficient G d := sf.remark hf.1
  have lg : LowMarks G d := lm.remarkable a hf.1
  have nn := he.nonneg ag sg (by omega)
  have price : cost G d ≤ cost H m - 160 - 205*(isolates H {u}).card -
      45*((m u : ℤ) + deg H u) := cost_bad a.inA hu uu m
  have iso : (isolates H {u}).card = 0 := by omega
  have hv' : v ∈ verts G := survives_delete hv ne iso
  have hs' : s ∈ verts G := survives_delete hs su.symm iso
  have count : weight G d + m u = weight H m + 2*deg H u := weight_del_exact a.inA hu m iso
  have cnt : P.card ≤ deg H u := link_count_le H u
  have pairs : ∀ e ∈ P, e.card = 2 := fun _ h => single_links_are_pairs a.inA hu iso h
  have use : UsesMarks G d (insert {v} P) :=
    link_extra_marks H (Finset.singleton_subset_iff.mpr hv') (by simpa using bv)
  have hc : comps G ⊆ touched G P := connected_meeting_links c hf
  have no : ¬ CanMeet G (insert {v} P) :=
    no_lift_unavailable (tau_del_of_forced a.inA.edges_nonempty
      (fun T hT hxT => uu ⟨T,hT,hxT⟩)) (by simpa using uv)
  apply no
  have fp : FreePairs G (insert {v} P) := by
    intro e h h2
    rcases Finset.mem_insert.mp h with rfl|h
    · simp at h2
    exact fun _ hp _ hq => linkDemands_nonadj a.inA hf.1 h hp hq
  have hfull : comps G ⊆ touched G (insert {v} P) := by
    intro C hC
    obtain ⟨e,h,hit⟩ := touch_iff.mp (hc hC)
    exact met_from_touch (Finset.mem_insert_of_mem h) hit
  refine Spare.serve l he ag sg lg use (single_plus_pairs v pairs) fp pairs (by omega) hfull
    sv.symm ?_ (by omega)
  intro F sp W sub
  have vs : s ∈ verts F := sp.verts_eq.symm ▸ hs'
  have vv : v ∈ verts F := sp.verts_eq.symm ▸ hv'
  have third : UsesMarks G (remark H G (pins {v})) (insert {v} P) :=
    link_extra_marks H (Finset.singleton_subset_iff.mpr hv') (fun _ h => pins_pos.mpr h)
  have used := (lift_smaller sp third).mono sub
  have small := used.count s vs
  have sing := used.count v vv
  rw [remark_apply vs,remark_apply hs'] at small
  rw [remark_apply vv,remark_apply hv'] at sing
  simp only [pins,Finset.mem_singleton,sv,↓reduceIte] at small sing
  refine ⟨⟨vs,?_,?_⟩,?_⟩
  · have := one_le_deg vs
    have := deg_mono (sp.sub.trans hf.1) s
    omega
  · rw [remark_apply vs,show d s = _ from remark_apply hs']
    omega
  by_cases sm : cost G d ≤ 136
  · exact .inl sm
  right
  rw [remark_apply vv,show d v = _ from remark_apply hv']
  omega

#print axioms spare_leaf
end PA757.Review.Psi
