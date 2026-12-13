import OldStar
/- The three-mark insertion as a star or a rectangle of coloured
   edges. This chooses a suitable degree-two point for the next deletion.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T F H C : sys} {b : ℝ → ℕ} {e f g I : link} {x y z a u v w : ℝ}

theorem inside (hc : C ∈ comps H) (he : e ∈ H) (hx : x ∈ e) (hv : x ∈ verts C) : e ∈ C :=
  (isClosedIn_of_mem_comps hc).2 _ he (Finset.not_disjoint_iff.mpr ⟨x,hx,hv⟩)

theorem Share.inside (s : Share H x y) (hc : C ∈ comps H) (hx : x ∈ verts C) : y ∈ verts C := by
  obtain ⟨e,he,xe,ye⟩ := s
  exact mem_verts_of_mem (Psi.inside hc he xe hx) ye

def Aim (R : sys) (x y z : ℝ) :=
  let T := del R {x}
  (∃ C ∈ comps T, y ∈ verts C ∧ z ∈ verts C ∧ ∃ f ∈ R \ T, f ∩ verts T ⊆ verts C) ∨
  (∀ f ∈ R \ T, (∃ a ∈ f, Share T y a) ∧ (∃ a ∈ f, Share T z a) ∧
    ∀ a ∈ f, a ≠ x → Share T y a ∨ Share T z a)

theorem col_after (g : Marks R I) (h : Col R I y a u) (hx : x ∈ I)
    (ne : x ≠ y) : ({y,a,u}:link) ∈ del R {x} := by
  apply Finset.mem_filter.mpr
  refine ⟨h.2,?_⟩
  have xa : x ≠ a := fun eq => g.outside h (eq ▸ hx)
  have xu : x ≠ u := fun eq => g.outside (g.graph.rev h) (eq ▸ hx)
  simp [ne,xa,xu]

theorem aim_star (g : Marks R I) (xy : x ≠ y) (xz : x ≠ z)
    (h : g.graph.Star x y z) : Aim R x y z := by
  obtain ⟨w,a,c,d,h1,h2,h3,h4⟩ := h
  have sy := col_after g h2 h1.1 xy
  have sz := col_after g h3 h1.1 xz
  have hw := mem_verts_of_mem sy (show w ∈ _ by simp)
  let T := del R {x}
  let C := compOf T w
  have hc : C ∈ comps T := mem_comps.mpr ⟨_,hw,rfl⟩
  have wc : w ∈ verts C := mem_verts_compOf hw
  have yc := inside hc sy (by simp) wc
  have zc := inside hc sz (by simp) wc
  have ac : ({a,c,d}:link) ∈ C := by
    have ax : x ≠ a := fun eq => h4.1 (eq ▸ h1.1)
    have cx : x ≠ c := fun eq => h4.2.1 (eq ▸ h1.1)
    have dx : x ≠ d := fun eq => h4.2.2.1 (eq ▸ h1.1)
    have at' : ({a,c,d}:link) ∈ T := Finset.mem_filter.mpr ⟨h4.2.2.2,by simp [ax,cx,dx]⟩
    exact inside hc at' (show c ∈ _ by simp) (mem_verts_of_mem yc (by simp))
  refine Or.inl ⟨C,hc,mem_verts_of_mem yc (by simp),mem_verts_of_mem zc (by simp),
    _,Cross.mem_removed h1.2 (by simp),?_⟩
  intro t ht
  obtain ⟨hv,hv'⟩ := Finset.mem_inter.mp ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · exact (Finset.disjoint_left.mp (disjoint_verts_del _ _) hv' (by simp)).elim
  · exact wc
  · exact mem_verts_of_mem ac (by simp)

theorem aim_rect (g : Marks R I) (xy : x ≠ y) (xz : x ≠ z)
    (h : g.graph.Rect x y z) : deg R x = 2 ∧ Aim R x y z := by
  obtain ⟨a,b,c,d,h1,h2,h3,h4⟩ := h
  obtain ⟨_,ac,ad,_,_,_⟩ := Paint.corners h1 h2 h3 h4 xy
  obtain ⟨dx,row⟩ := g.row h1 h2 ac ad
  have sy := col_after g h3 h1.1 xy
  have sz := col_after g h4 h1.1 xz
  have ya : Share (del R {x}) y a := ⟨_,sy,by simp,by simp⟩
  have yc : Share (del R {x}) y c := ⟨_,sy,by simp,by simp⟩
  have zb : Share (del R {x}) z b := ⟨_,sz,by simp,by simp⟩
  have zd : Share (del R {x}) z d := ⟨_,sz,by simp,by simp⟩
  refine ⟨dx,Or.inr ?_⟩
  intro f hf
  rcases row f (Finset.mem_sdiff.mp hf).1 (single_lost_mem hf) with rfl|rfl
  · refine ⟨⟨a,by simp,ya⟩,⟨b,by simp,zb⟩,?_⟩
    intro t ht tn
    simp only [Finset.mem_insert,Finset.mem_singleton,tn,false_or] at ht
    rcases ht with rfl|rfl
    · exact .inl ya
    · exact .inr zb
  · refine ⟨⟨c,by simp,yc⟩,⟨d,by simp,zd⟩,?_⟩
    intro t ht tn
    simp only [Finset.mem_insert,Finset.mem_singleton,tn,false_or] at ht
    rcases ht with rfl|rfl
    · exact .inl yc
    · exact .inr zd

theorem select_mark (a : Allowed R) (sub : I ⊆ verts R) (g : Marks R I)
    (h3 : I.card = 3) (free : ¬ F7Free (insert I R)) (notall : ¬ ∀ x ∈ I, deg R x = 1) :
    ∃ x y z, I = {x,y,z} ∧ deg R x = 2 ∧ Aim R x y z := by
  push Not at notall
  obtain ⟨x,hx,dx⟩ := notall
  have d2 : deg R x = 2 := by have := one_le_deg (sub hx); have := g.low _ hx; omega
  obtain ⟨y,z,xy,xz,yz,eq⟩ := exists_eq_triple h3 hx
  have hy : y ∈ I := by rw [eq]; simp
  have hz : z ∈ I := by rw [eq]; simp
  have h := g.witness a.inA.2 hx hy hz xy xz yz (by rwa [← eq])
  rcases h with star|rect|rect|rect
  · exact ⟨x,y,z,eq,d2,aim_star g xy xz star⟩
  · exact ⟨x,y,z,eq,aim_rect g xy xz rect⟩
  · exact ⟨y,x,z,eq.trans (Finset.insert_comm _ _ _),aim_rect g xy.symm yz rect⟩
  · refine ⟨z,x,y,?_,aim_rect g xz.symm yz.symm rect⟩
    rw [eq,Finset.insert_comm z x,Finset.pair_comm z y]

#print axioms select_mark
end PA757.Review.Psi
