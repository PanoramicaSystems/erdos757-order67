import CubicSize
/- Enlarge one side of a partition by every outside triple with two points there.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

noncomputable def exterior (H A : sys) := (H \ A).filter (fun e => (e ∩ verts A).Nonempty)
noncomputable def minority (A : sys) (e : link) :=
    if 2 ≤ (e ∩ verts A).card then e \ verts A else e ∩ verts A

theorem Challenge.exterior3 (h : Challenge H M) (sa : A ⊆ H) (sb : B ⊆ H) (na : A.Nonempty)
    (nb : B.Nonempty) (dis : Disjoint (verts A) (verts B)) : 3 ≤ (exterior H A).card := by
  let T := H.filter (fun g => 2 ≤ (g ∩ verts A).card)
  have sub : T ⊆ H := Finset.filter_subset _ _
  have le : A ⊆ T := by
    intro e he
    refine Finset.mem_filter.mpr ⟨sa he,?_⟩
    rw [Finset.inter_eq_left.mpr (edge_subset_verts he),h.a.inA.1.card3 _ (sa he)]
    decide
  have strict : T ⊂ H := by
    refine ⟨sub,?_⟩
    intro hh
    obtain ⟨e,he⟩ := nb
    have := (Finset.mem_filter.mp (hh (sb he))).2
    have d : Disjoint e (verts A) := dis.symm.mono_left (edge_subset_verts he)
    rw [Finset.disjoint_iff_inter_eq_empty.mp d,Finset.card_empty] at this
    omega
  have sm : ∀ g ∈ exterior H A, (minority A g).card ≤ 1 := by
    intro g hg
    have := h.a.inA.1.card3 _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hg).1).1
    have := Finset.card_sdiff_add_card_inter g (verts A)
    unfold minority
    split <;> omega
  have cover : border H T ⊆ (exterior H A).biUnion (minority A) := by
    intro y hy
    obtain ⟨yt,yh⟩ := Finset.mem_inter.mp hy
    by_cases ya : y ∈ verts A
    · obtain ⟨g,hg,yg⟩ := in_verts_iff.mp yh
      obtain ⟨gh,gt⟩ := Finset.mem_sdiff.mp hg
      have low : ¬ 2 ≤ (g ∩ verts A).card := fun c => gt (Finset.mem_filter.mpr ⟨gh,c⟩)
      have yi := Finset.mem_inter.mpr ⟨yg,ya⟩
      exact Finset.mem_biUnion.mpr ⟨g,Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨gh,fun ga => gt (le ga)⟩,⟨y,yi⟩⟩,by rwa [minority,ite_eq_right low]⟩
    obtain ⟨g,hg,yg⟩ := in_verts_iff.mp yt
    obtain ⟨gh,hi⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_biUnion.mpr ⟨g,Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨gh,fun ga => ya (mem_verts_of_mem ga yg)⟩,
        Finset.card_pos.mp (by omega)⟩,?_⟩
    rw [minority,ite_eq_left hi]
    exact Finset.mem_sdiff.mpr ⟨yg,ya⟩
  have count := (h.width strict (na.mono le)).trans ((Finset.card_le_card cover).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum sm)))
  simpa using count

theorem View.see3 (r : View H K F D M x b) (s : Sides F A B) :
    3 ≤ (seen F D A).card := by
  have le := r.base.exterior3 (s.sub.trans r.sub.1) (s.rev.sub.trans r.sub.1)
    (nonempty_of_mem_comps s.ha) (nonempty_of_mem_comps s.hb) s.dis
  have ss : exterior H A ⊆ H \ F := by
    intro g hg
    obtain ⟨hga,meet⟩ := Finset.mem_filter.mp hg
    obtain ⟨gh,ga⟩ := Finset.mem_sdiff.mp hga
    exact Finset.mem_sdiff.mpr ⟨gh,fun gf => ga ((isClosedIn_of_mem_comps s.ha).2 g gf
      (Finset.not_disjoint_iff.mpr (by simpa only [Finset.Nonempty,Finset.mem_inter] using meet)))⟩
  have v : (verts H \ verts F).card ≤ 2 := by
    rw [r.sp.verts_eq,r.eq,r.base.lost_one r.hx];simp
  refine le.trans (Finset.card_le_card_of_injOn (fun g => g ∩ verts F) ?_
    (fun _ hg _ hk => links_inj r.base.a.inA v (ss hg) (ss hk)))
  intro g hg
  obtain ⟨gh,gf⟩ := Finset.mem_sdiff.mp (ss hg)
  obtain ⟨y,hy⟩ := (Finset.mem_filter.mp hg).2
  obtain ⟨yg,ya⟩ := Finset.mem_inter.mp hy
  refine seen_iff.mpr ⟨?_,meeting_of_mem s.ha
    (Finset.mem_inter.mpr ⟨yg,verts_mono s.sub ya⟩) ya⟩
  change g ∩ verts F ∈ D
  rw [r.sp.verts_eq]
  by_cases gk : g ∈ K
  · rw [Finset.inter_eq_left.mpr (edge_subset_verts gk),r.demands]
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨gk,gf⟩)
  exact (r.old (Finset.mem_sdiff.mpr ⟨gh,gk⟩)).1

#print axioms View.see3
end PA757.Review.Psi
