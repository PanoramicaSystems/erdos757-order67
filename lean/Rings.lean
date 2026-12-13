import NoPlain
/- CycleBasic restricted to ordinary points. Every challenge contains one.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings

variable {H : sys} {x y z v w a b c d p : ℝ} {e f g : link}

structure Frame (H : sys) where
  M : ℕ
  root : Challenge H M

theorem Frame.minD (s : Frame H) (hx : x ∈ verts H) : 2 ≤ deg H x := s.root.min_deg hx
theorem Frame.no222 (s : Frame H) : No222 H := s.root.no222
theorem Frame.sep (s : Frame H) : SeparateLeaves H := s.root.separateLeaves

theorem Frame.ordinary (s : Frame H) : ∃ v, deg H v = 2 ∧ ¬ Exceptional H s.M v := by
  by_contra! hn
  have pack : Pack H (lowPts H) := by
    constructor
    · intro x hx
      obtain ⟨_,_,_,_,k⟩ := hn x (mem_lowPts.mp hx)
      exact k.eligible
    intro x hx y hy z sx sy
    exact ((hn x (mem_lowPts.mp hx)).only sx sy.symm (mem_lowPts.mp hy)).symm
  have j : J H = (lowPts H).card := by
    have := s.root.count
    have := J_deficit s.root.a
    have := pack.le
    omega
  obtain ⟨x,dx⟩ := s.root.low
  obtain ⟨_,_,_,_,k⟩ := hn x dx
  exact s.root.all_low j k.good.1

structure Outer (H : sys) (x a b : ℝ) : Prop where
  edge : {x,a,b} ∈ H
  dx : deg H x = 3
  da : deg H a = 2
  db : deg H b = 2

theorem Frame.L (s : Frame H) : IsL3 H := s.root.a.inA.1
theorem Frame.sd (s : Frame H) (x : ℝ) : deg H x ≤ 3 := s.root.a.subcubic x

theorem Frame.degs (s : Frame H) (he : e ∈ H) (hx : x ∈ e) :
    deg H x = 2 ∨ deg H x = 3 := by
  have h := s.minD (mem_verts_of_mem he hx)
  have k := s.sd x
  omega

theorem Outer.flip (h : Outer H x a b) : Outer H x b a := by
  exact ⟨mem_of_perm h.edge (by intro; tauto), h.dx,h.db,h.da⟩

theorem Outer.ax (h : Outer H x a b) : (adjGraph H).Adj x a :=
  inc h.edge (by simp) (by simp) (unequal_deg h.dx h.da)

theorem Outer.not_mem (h : Outer H x a b) (dy : deg H y = 3) (hy : x ≠ y) :
    y ∉ ({x,a,b} : link) := by
  simp [hy.symm, unequal_deg dy h.da, unequal_deg dy h.db]

theorem Outer.not_core (h : Outer H x a b) (dy : deg H y = 3) (hy : x ≠ y)
    (hye : y ∈ e) : ({x,a,b} : link) ≠ e :=
  fun he => h.not_mem dy hy (he.symm ▸ hye)

theorem Frame.label (s : Frame H) (ord : ¬ Exceptional H s.M v) (dv : deg H v = 2) (he : e ∈ H) (hv : v ∈ e) :
    ∃ x a, e = {x,v,a} ∧ Outer H x v a := by
  obtain ⟨x,a,hvx,hva,hxa,rfl⟩ := exists_eq_triple (s.L.card3 _ he) hv
  obtain ⟨f,hf,hvf,hne⟩ := exists_other_edge dv he hv
  obtain ⟨c,d,hvc,hvd,hcd,rfl⟩ := exists_eq_triple (s.L.card3 _ hf) hvf
  have lim : deg H x = 3 → deg H a ≠ 3 := by
    intro dx
    rcases s.degs hf (show c ∈ _ by simp) with dc | dc
    · have dd := (s.degs hf (show d ∈ _ by simp)).resolve_left (s.no222 hf dv dc)
      have he' : ({v,c,d} : link) = {v,d,c} := by apply tri_eq_of_perm; intro; tauto
      rw [he'] at hf hne
      exact s.root.at_most ord dv he hf hne.symm dx dd
    · exact s.root.at_most ord dv he hf hne.symm dx dc
  rcases s.degs he (show x ∈ _ by simp) with dx | dx
  · have da := (s.degs he (show a ∈ _ by simp)).resolve_left (s.no222 he dv dx)
    exact ⟨a,x,by apply tri_eq_of_perm; intro; tauto,
      mem_of_perm he (by intro; tauto), da, dv, dx⟩
  · have da := (s.degs he (show a ∈ _ by simp)).resolve_right (lim dx)
    exact ⟨x,a,by apply tri_eq_of_perm; intro; tauto,
      mem_of_perm he (by intro; tauto), dx, dv, da⟩


theorem Outer.ordinary (o : Outer H x a b) (s : Frame H) : ¬ Exceptional H s.M a := by
  intro bad
  have ne := (triple_ne s.L o.edge).2.2
  have := bad.cubic ⟨_,o.edge,by simp,by simp⟩ ne.symm
  have := o.db
  omega

theorem Outer.never (o : Outer H x a b) (s : Frame H) (sh : Share H x y) :
    ¬ Exceptional H s.M y := by
  intro bad
  have eq := bad.only sh.symm ⟨_,o.edge,by simp,by simp⟩ o.da
  subst y
  exact o.ordinary s bad

theorem Frame.not_eligible (s : Frame H) (ord : ¬ Exceptional H s.M v) :
    ¬ Eligible H v := by
  intro ev
  have dv := le_antisymm ev.low (s.minD ev.mem)
  obtain ⟨e,he,ve⟩ := in_verts_iff.mp ev.mem
  obtain ⟨f,hf,vf,ne⟩ := exists_other_edge dv he ve
  obtain ⟨x,a,rfl,o⟩ := s.label ord dv he ve
  obtain ⟨y,b,rfl,o'⟩ := s.label ord dv hf vf
  have k : (adjGraph H).Adj x y := by
    have h1 : ({v,x,a}:link) ∈ H := mem_of_perm he (by intro;tauto)
    have h2 : ({v,y,b}:link) ∈ H := mem_of_perm hf (by intro;tauto)
    exact s.root.meets ord dv h1 h2 (by
      intro eq
      apply ne
      calc
        _ = ({v,y,b}:link) := by apply tri_eq_of_perm;intro;tauto
        _ = {x,v,a} := by rw [← eq];apply tri_eq_of_perm;intro;tauto) o.dx o'.dx
  have := ev.opp _ he _ hf ne.symm ve vf x (by simp) (unequal_deg o.dx dv)
    y (by simp) (unequal_deg o'.dx dv) x (Share.self (mem_verts_of_mem he (by simp)))
    (adj_iff_incident.mp k.symm).2
  exact unequal_deg o.dx dv this

#print axioms Frame.not_eligible
end PA757.Review.Psi.Rings

