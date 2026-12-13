import AfterOne
/- The split at a cubic point and the complete demand list, joins included.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

structure View (H K F D : sys) (M : ℕ) (x : ℝ) (b : ℝ → ℕ) : Prop where
  base : Challenge H M
  dx : deg H x = 3
  eq : K = del H {x}
  sp : Splits K (remark H K 0) F
  marks : b = remark K F (remark H K 0)
  demands : D = linkDemands H K ∪ (K \ F)
  pcs : Pieces F b
  cost_le : cost F b ≤ val H + 270
  weight_eq : weight F b = 6 + 3*(K \ F).card
  used : UsesMarks F b D
  free : FreePairs F D
  low : LowMarks F b
  bad : ¬ CanMeet F D
  short : ∃ W ⊆ D, Failure F b W

theorem Challenge.view (h : Challenge H M) (dx : deg H x = 3) :
    ∃ K F D b, View H K F D M x b := by
  let K := del H {x}
  let d := remark H K 0
  have hx : x ∈ verts H := mem_verts_of_deg_pos (by omega)
  have sub : K ⊂ H := del_strict hx
  have a := h.a.mono sub.1
  have m := (Finset.card_lt_card sub).trans_le h.m
  have e : cost K d ≤ val H + 270 := h.cubic_price dx
  have := h.v
  obtain ⟨F,sp⟩ := h.prior.all_splits a (h.c.remark sub) m (by unfold d at e;omega)
    (h.after_avail hx)
  have p := split_pieces h.prior h.light a sp m.le (fun _ => m) (by omega) (by unfold d at e;omega)
  have um : UsesMarks K (remark H K 0) (linkDemands H K) := linkDemands_marks 0
  have fp := linkDemands_freePairs h.a.inA sub.1
  have t : ∀ e ∈ K \ F, e.card = 3 := fun _ he => a.inA.1.card3 _ (Finset.mem_sdiff.mp he).1
  have lm := (low_zero H).remarkable h.a sub.1
  have bad : ¬ CanMeet K (linkDemands H K) :=
    (h.avail _ hx).not_meet_links h.a.inA (Finset.Subset.refl _)
  have le : (verts H \ verts K).card ≤ 2 := by rw [h.lost_one hx,Finset.card_singleton];decide
  refine ⟨K,F,_,_,h,dx,rfl,sp,rfl,rfl,p,(cost_split a.inA sp).trans e,?_,
    um.add_joins sp,fp.add_triples sp.sub t,lm.split a sp,fun g => bad (sp.meet_of_meet_joins g),
    split_failure a sp p lm um (linkDemands_pairList h.a.inA le) fp
      (fun _ he => linkDemands_of_del_size h.a.inA he) bad⟩
  rw [sp.weight_eq a.inA,h.six dx]

namespace View
variable (r : View H K F D M x b)
include r
theorem hx : x ∈ verts H := mem_verts_of_deg_pos (by rw [r.dx];decide)
theorem strict : K ⊂ H := by rw [r.eq];exact del_strict r.hx
theorem sub : F ⊂ H := Finset.ssubset_of_subset_of_ssubset r.sp.sub r.strict
theorem ha : Allowed K := r.base.a.mono r.strict.1
theorem m : K.card + 3 = H.card := by
  rw [r.eq,← r.dx,← card_eq_card_del_add_deg]
theorem small : F.card + 3 ≤ M := by
  have := r.m
  have := Finset.card_le_card r.sp.sub
  have := r.base.m
  omega
theorem vk : verts K = (verts H).erase x := by rw [r.eq,r.base.after_one]
theorem vf : verts F = (verts H).erase x := r.sp.verts_eq.trans r.vk
theorem nox : x ∉ verts F := by rw [r.vf];simp
theorem n : (verts F).card + 1 = (verts H).card := by rw [r.vf,Finset.card_erase_add_one r.hx]
theorem t : tau H = tau F + 1 := by rw [r.sp.tau_eq,r.eq,r.base.tau_one r.hx]
theorem mi : MarkedIn H F b := by
  have mi : MarkedIn H H 0 := by simp [MarkedIn,border,verts]
  rw [r.marks]
  exact (mi.down r.strict.1).down r.sp.sub
theorem cap : cost F b ≤ 287 := by have := r.cost_le;have := r.base.v;omega
theorem tri (he : e ∈ K \ F) : e.card = 3 := r.ha.inA.1.card3 _ (Finset.mem_sdiff.mp he).1
theorem pair (he : e ∈ linkDemands H K) : e.card = 2 := by
  rw [r.eq] at he
  exact single_links_are_pairs r.base.a.inA r.hx
    (by unfold isolates;rw [r.base.lost_one r.hx];simp) he
theorem count : (linkDemands H K).card = 3 := by
  rw [r.eq,links_count r.base.a.inA (by rw [r.base.lost_one r.hx];simp),single_loss_eq,r.dx]
theorem dis : Disjoint (linkDemands H K) (K \ F) := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  have := r.tri he'
  have := r.pair he
  omega
theorem num : D.card = 3 + (K \ F).card := by
  rw [r.demands,Finset.card_union_of_disjoint r.dis,r.count]
theorem sizes (he : e ∈ D) : 2 ≤ e.card := by
  rw [r.demands] at he
  rcases Finset.mem_union.mp he with h|h
  · exact (r.pair h).ge
  rw [r.tri h];decide
theorem full : size D = weight F b := by
  rw [size,r.demands,Finset.sum_union r.dis, r.weight_eq]
  rw [Finset.sum_congr (s₁:=linkDemands H K) rfl (fun _ he => r.pair he),
    Finset.sum_congr (s₁:=K \ F) rfl (fun _ he => r.tri he),
    Finset.sum_const,Finset.sum_const,r.count,smul_eq_mul,smul_eq_mul]
  omega
theorem point (he : e ∈ D) (hy : y ∈ e) : y ∈ verts F := r.used.onVerts (mem_verts_of_mem he hy)
theorem marked (he : e ∈ D) (hy : y ∈ e) : 0 < b y := mark_of r.used (mem_verts_of_mem he hy)
theorem lm (he : e ∈ D) (hy : y ∈ e) : deg F y ≤ 2 := r.low y (r.point he hy) (r.marked he hy)
theorem old (he : e ∈ H \ K) : e ∩ verts K ∈ D ∧ insert x (e ∩ verts K) = e := by
  have xe : x ∈ e := spoke (r.eq ▸ he)
  refine ⟨r.demands ▸ Finset.mem_union_left _ (linkDemands_mem.mpr ⟨e,he,rfl⟩),?_⟩
  rw [r.vk]
  ext y
  simp only [Finset.mem_insert,Finset.mem_inter,Finset.mem_erase]
  exact ⟨fun h => h.elim (fun h => h.symm ▸ xe) And.left,
    fun ye => or_iff_not_imp_left.mpr fun n =>
      ⟨ye,n,mem_verts_of_mem (Finset.mem_sdiff.mp he).1 ye⟩⟩
theorem restore (he : e ∈ linkDemands H K) : insert x e ∈ H := by
  obtain ⟨g,hg,rfl⟩ := linkDemands_mem.mp he
  rw [(r.old hg).2]
  exact (Finset.mem_sdiff.mp hg).1

end View

theorem Challenge.residual (h : Challenge H M) (v : Vector H 21 18 9) (dx : deg H x = 3)
    (eq : K = del H {x}) (c : CutFree K) : Residual20 K := by
  obtain ⟨L,F,D,b,r⟩ := h.view dx
  have rl := r.eq.trans eq.symm
  subst L
  have := r.n
  rw [r.sp.verts_eq] at this
  have := r.m
  have := r.t
  rw [r.sp.tau_eq] at this
  obtain ⟨n,m,t⟩ := v
  have bad : ¬ CanMeet K (linkDemands H K) := by
    rw [eq]; exact (h.avail _ r.hx).not_meet_links h.a.inA (Finset.Subset.refl _)
  have kn : x ∉ verts K := by rw [r.vk];simp
  refine ⟨r.ha,c,⟨by omega,by omega,by omega⟩,H,linkDemands H K,remark H K 0,x,h.a.inA,
    r.strict.1,kn,fun _ he => r.restore he,r.ha,h.c.remark r.strict,
    (low_zero H).remarkable h.a r.strict.1,linkDemands_marks 0,r.count,fun _ he => r.pair he,
    ?_,linkDemands_freePairs h.a.inA r.strict.1,bad,by rw [eq]; exact h.six dx⟩
  rw [eq]
  intro i hi j hj ne
  obtain ⟨e,he,rfl⟩ := linkDemands_mem.mp hi
  obtain ⟨f,hf,rfl⟩ := linkDemands_mem.mp hj
  exact link_disjoint h.a.inA he hf (by rintro rfl;exact ne rfl)

#print axioms Challenge.view
end PA757.Review.Psi
