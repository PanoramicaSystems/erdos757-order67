import Narrow
/- Primary claim 1 and separated supports, Local §4.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F D W C : sys} {b : ℝ → ℕ} {e f X T : link} {x y : ℝ} {M j k : ℕ}

theorem Light.low_cost (l : Light M j) (he : Prior M) (a : Allowed H) (s : Sufficient H b)
    (m : H.card < M) (n : H.card < j) (h : cost H b ≤ 24) (u : UsesMarks H b D)
    (ne : ∀ e ∈ D, e.Nonempty) : CanMeet H D := by
  obtain ⟨F,sp⟩ := he.splits a s m (by omega)
  have p := split_pieces he l a sp m.le (fun _ => m) n (by omega)
  apply sp.meet_of_meet_joins
  refine p.all_marks ((cost_split a.inA sp).trans h) (u.add_joins sp) ?_
  intro e he
  rcases Finset.mem_union.mp he with he|he
  · exact ne _ he
  exact a.inA.edges_nonempty e (Finset.mem_sdiff.mp he).1

theorem pair_subset (hx : x ∈ verts H) (hy : y ∈ verts H) : ({x,y} : link) ⊆ verts H :=
  Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩

theorem deleted (he : Prior M) (a : Allowed H) (c : CutFree H) (m : H.card ≤ M)
    (hx : X ⊆ verts H) (ne : X.Nonempty) : 0 ≤ cost (del H X) (remark H (del H X) 0) :=
  he.nonneg (a.mono (del_subset H X)) (c.remark (del_ssubset hx ne))
    ((Finset.card_lt_card (del_ssubset hx ne)).trans_le m)

theorem Light.compatible (l : Light M j) (he : Prior M) (a : Allowed H)
    (c : CutFree H) (m : H.card ≤ M) (n : H.card ≤ j) (v : val H ≤ 29)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (d : 4 ≤ deg H x + deg H y) : ¬ Incomp H x y := by
  intro ip
  have av := he.all_free a c m (by omega) _ hx
  have hn := av.ne_of_incomp ip
  have h := cost_pair a.inA hx hy hn 0
  simp only [Pi.zero_apply,Nat.cast_zero] at h
  have h0 := incomp_del_le a.inA hn ip
  have sb := pair_subset hx hy
  have ne : ({x,y} : link).Nonempty := by simp
  have := deleted he a c m sb ne
  have hv : cost H 0 + 90 ≤ 29 := v
  have hz : (isolates H {x,y}).card = 0 := by omega
  have hc : (verts H \ verts (del H {x,y})).card ≤ 2 := by
    rw [removed_count sb,Finset.card_pair hn,hz]
  have hs := del_ssubset sb ne
  have := pair_loss_le a.inA hn
  have := Finset.card_sdiff_add_card_eq_card hs.1
  apply av.not_meet_links a.inA (del_pair_subset H x y)
  apply l.serve he (a.mono hs.1) (c.remark hs) ((low_zero H).remarkable a hs.1)
    (linkDemands_marks 0) (linkDemands_pairList a.inA hc) (linkDemands_freePairs a.inA hs.1)
    (fun _ h => linkDemands_of_del_size a.inA h) (by omega) (by omega)
  by_cases hxy : Share H x y
  · have := (Narrow.pair hxy).incomp a.inA hx hy hn ip
    omega
  exact Or.inr ⟨by omega,fun _ h => nonadj_links a.inA hxy hz h⟩

theorem Light.corner (l : Light M j) (he : Prior M) (a : Allowed H)
    (c : CutFree H) (m : H.card ≤ M) (n : H.card ≤ j) (v : val H ≤ 29)
    (he' : e ∈ H) (hx : x ∈ e) (hy : y ∈ e) (hne : x ≠ y) (dx : deg H x = 1) :
    deg H y = 2 := by
  have hp := one_le_deg (mem_verts_of_mem he' hy)
  have h1 : deg H y ≠ 1 := by
    intro h
    have he3 := a.inA.1.card3 _ he'
    rw [c.double_leaf a.inA he' hx hy hne dx h,value_single he3] at v
    omega
  have hd : ¬ 4 ≤ deg H x + deg H y := fun h => l.compatible he a c m n v
    (mem_verts_of_mem he' hx) (mem_verts_of_mem he' hy) h (leaf_incomp dx he' hx hy hne)
  omega

theorem Light.separated (l : Light M j) (he : Prior M) (a : Allowed H)
    (c : CutFree H) (m : H.card ≤ M) (n : H.card ≤ j) (v : val H ≤ 107)
    (he' : e ∈ H) (hf : f ∈ H) (hef : e ≠ f) (hx : x ∈ e) (hy : y ∈ f)
    (dx : deg H x = 1) (dy : deg H y = 1) : Disjoint e f := by
  apply Finset.disjoint_left.mpr
  intro z hze hzf
  have dz := two_le_deg he' hf hze hzf hef
  have hzx : x ≠ z := by intro h; rw [h] at dx; omega
  have hzy : y ≠ z := by intro h; rw [h] at dy; omega
  have hxy : x ≠ y := fun h => hef (leaf_only dy hf hy he' (h ▸ hx))
  have hx' := leaf_isolated dx he' hx hze hzx
  have hy' := leaf_isolated dy hf hy hzf hzy
  have hi : 1 < (isolates H {z}).card := Finset.one_lt_card.mpr ⟨x,hx',y,hy',hxy⟩
  have hz := mem_verts_of_mem he' hze
  have hs := del_strict hz
  have hd := Finset.card_lt_card hs
  have av := he.all_free a c m (by omega) _ hz
  have h := cost_one a.inA hz 0
  simp only [Pi.zero_apply,Nat.cast_zero] at h
  have h0 := (tau_del_bounds a.inA {z}).2
  rw [Finset.card_singleton] at h0
  have hv : cost H 0 + 90 ≤ 107 := v
  have := he.nonneg (a.mono hs.1) (c.remark hs) (by omega)
  apply av.not_meet_links a.inA (Finset.Subset.refl _)
  apply l.low_cost he (a.mono hs.1) (c.remark hs) (by omega) (by omega) (by omega)
    (linkDemands_marks 0)
  intro g hg
  obtain ⟨g,hgg,rfl⟩ := linkDemands_mem.mp hg
  have hgm := (Finset.mem_sdiff.mp hgg).1
  by_contra hn
  have hsub : g ⊆ verts H \ verts (del H {z}) := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨mem_verts_of_mem hgm hp,fun h =>
      hn ⟨p,Finset.mem_inter.mpr ⟨hp,h⟩⟩⟩
  have hcount := removed_count (Finset.singleton_subset_iff.mpr hz)
  rw [Finset.card_singleton] at hcount
  have := a.inA.1.card3 _ hgm
  have eq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have xg : x ∈ g := eq.symm ▸ (Finset.mem_sdiff.mp hx').1
  have yg : y ∈ g := eq.symm ▸ (Finset.mem_sdiff.mp hy').1
  exact hef ((leaf_only dx he' hx hgm xg).symm.trans (leaf_only dy hf hy hgm yg))

#print axioms Light.compatible
#print axioms Light.separated
end PA757.Review.Psi
