import ArcSquare
/- CycleClosed and CycleCover. At this order the small cover contradicts S directly.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys}
  {x y z w u v a b c d p q r t : ℝ} {e f g : link}

variable {V T : link}

def Near (H : sys) (V : link) (a : ℝ) : Prop :=
  ∀ e ∈ H, a ∈ e → (e ∩ V).Nonempty

def Handled (H : sys) (V T : link) (x : ℝ) : Prop :=
  ∀ e ∈ H, x ∈ e → (e ∩ T).Nonempty ∧ ∀ a ∈ e, Near H V a

theorem near_self (hx : x ∈ V) : Near H V x :=
  fun _ _ h => ⟨x,Finset.mem_inter.mpr ⟨h,hx⟩⟩

theorem Arc.near (ha : Arc H x a y) (hx : x ∈ V) (hy : y ∈ V) : Near H V a := by
  obtain ⟨b,o⟩ := ha.left
  obtain ⟨c,o'⟩ := ha.right
  have ne := o.not_core ha.dy ha.ne (e := {y,a,c}) (by simp)
  intro e he hae
  rcases eq_of_two_of_deg ha.da.le o.edge o'.edge (by simp) (by simp) ne he hae with h | h
  · exact near_self hx e he (by rw [h]; simp)
  · exact near_self hy e he (by rw [h]; simp)

structure Core (H : sys) (V T e : link) : Prop where
  edge : e ∈ H
  sub : e ⊆ V
  hit : (e ∩ T).Nonempty

theorem Outer.not_inner (_s : Frame H) (o : Outer H x a b) (hv : ∀ i ∈ V, deg H i = 3)
    (ce : Core H V T e) : ({x,a,b} : link) ≠ e := by
  have h := o.da
  intro he
  have := hv a (ce.sub (by rw [← he]; simp))
  omega

theorem Frame.handle (s : Frame H) (hv : ∀ i ∈ V, deg H i = 3)
    (ce : Core H V T e) (cf : Core H V T f)
    (hxe : x ∈ e) (hxf : x ∈ f) (hef : e ≠ f)
    (xy : Next H x y) (xz : Next H x z) (hne : y ≠ z)
    (hy : y ∈ V) (hz : z ∈ V)
    (choice : x ∈ T ∨ ∃ a ∈ T, Arc H x a y) : Handled H V T x := by
  obtain ⟨a,ha⟩ := xy
  obtain ⟨b,hb⟩ := xz
  have o := s.outer_of_arcs ha hb hne
  have hx := ce.sub hxe
  intro g hg hxg
  rcases eq_of_three_of_deg (s.sd x) o.edge ce.edge cf.edge (by simp) hxe hxf
    (o.not_inner s hv ce) (o.not_inner s hv cf) hef hg hxg with h|h|h
  · subst g
    constructor
    · rcases choice with hxT|⟨d,hdT,hd⟩
      · exact ⟨x,Finset.mem_inter.mpr ⟨by simp,hxT⟩⟩
      · exact ⟨d,Finset.mem_inter.mpr ⟨s.point_on o hd,hdT⟩⟩
    · intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl
      · exact near_self hx
      · exact ha.near hx hy
      · exact hb.near hx hz
  · subst g
    exact ⟨ce.hit,fun _ hp => near_self (ce.sub hp)⟩
  · subst g
    exact ⟨cf.hit,fun _ hp => near_self (cf.sub hp)⟩

theorem Frame.close (s : Frame H) (he : e ∈ H) (hx : x ∈ e) (hxV : x ∈ V)
    (hh : ∀ i ∈ V, Handled H V T i) : IsTransversal H T := by
  classical
  let F := H.filter fun e => (e ∩ V).Nonempty
  have hn : F.Nonempty := ⟨e,Finset.mem_filter.mpr
    ⟨he,x,Finset.mem_inter.mpr ⟨hx,hxV⟩⟩⟩
  have key : ∀ f ∈ F, (f ∩ T).Nonempty ∧ ∀ a ∈ f, Near H V a := by
    intro f hf
    obtain ⟨hf,i,hi⟩ := Finset.mem_filter.mp hf
    exact hh i (Finset.mem_inter.mp hi).2 f hf (Finset.mem_inter.mp hi).1
  have ha := s.root.a.inA
  have hF : F = H := by
    apply eq_of_closed (Finset.filter_subset _ _) hn ha.edges_nonempty (s.root.c.ncomp_eq_one ha)
    intro g hg hmeet
    obtain ⟨a,hag,haF⟩ := Finset.not_disjoint_iff.mp hmeet
    obtain ⟨f,hf,haf⟩ := in_verts_iff.mp haF
    exact Finset.mem_filter.mpr ⟨hg,(key f hf).2 a haf g hg hag⟩
  exact fun f hf => (key f (hF.symm ▸ hf)).1

theorem Hex.far (h : Hex H t r x y z w) (s : Frame H) :
    t ≠ y ∧ r ≠ z ∧ x ≠ w := by
  constructor
  · rintro rfl
    exact s.no_triangle h.rx.rev h.xy h.tr.rev
  constructor
  · rintro rfl
    exact s.no_triangle h.rx.rev h.xy h.yz.rev
  · rintro rfl
    exact s.no_triangle h.xy.rev h.yz h.zw.rev



theorem Hex.cover (h : Hex H t r x y z w) (s : Frame H) : tau H ≤ 4 := by
  obtain ⟨xy,xz,yz⟩ := triple_ne s.L h.xyz
  obtain ⟨yr,yw,rw⟩ := triple_ne s.L h.yrw
  obtain ⟨tr,tx,rx⟩ := triple_ne s.L h.trx
  obtain ⟨tw,tz,wz⟩ := triple_ne s.L h.twz
  obtain ⟨ty,rz,xw⟩ := h.far s
  obtain ⟨a,ha⟩ := h.tr
  obtain ⟨b,hb⟩ := h.yz
  let V : link := {t,r,x,y,z,w}
  let T : link := {x,w,a,b}
  have hv : ∀ i ∈ V, deg H i = 3 := by
    intro i hi
    simp only [V,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.tr.dx
    · exact h.rx.dx
    · exact h.xy.dx
    · exact h.yz.dx
    · exact h.zw.dx
    · exact h.wt.dx
  have kxyz : Core H V T {x,y,z} :=
    ⟨h.xyz,by simp [Finset.insert_subset_iff,V],x,Finset.mem_inter.mpr ⟨by simp,by simp [T]⟩⟩
  have kyrw : Core H V T {y,r,w} :=
    ⟨h.yrw,by simp [Finset.insert_subset_iff,V],w,Finset.mem_inter.mpr ⟨by simp,by simp [T]⟩⟩
  have ktrx : Core H V T {t,r,x} :=
    ⟨h.trx,by simp [Finset.insert_subset_iff,V],x,Finset.mem_inter.mpr ⟨by simp,by simp [T]⟩⟩
  have ktwz : Core H V T {t,w,z} :=
    ⟨h.twz,by simp [Finset.insert_subset_iff,V],w,Finset.mem_inter.mpr ⟨by simp,by simp [T]⟩⟩
  have nt : ({t,r,x} : link) ≠ {t,w,z} := by
    intro he
    have hm : r ∈ ({t,w,z} : link) := by rw [← he]; simp
    simp [tr.symm,rw,rz] at hm
  have nr : ({y,r,w} : link) ≠ {t,r,x} := by
    intro he
    have hm : y ∈ ({t,r,x} : link) := by rw [← he]; simp
    simp [ty.symm,yr,xy.symm] at hm
  have nx : ({x,y,z} : link) ≠ {t,r,x} := by
    intro he
    have hm : y ∈ ({t,r,x} : link) := by rw [← he]; simp
    simp [ty.symm,yr,xy.symm] at hm
  have ny : ({x,y,z} : link) ≠ {y,r,w} := by
    intro he
    have hm : x ∈ ({y,r,w} : link) := by rw [← he]; simp
    simp [xy,rx.symm,xw] at hm
  have nz : ({x,y,z} : link) ≠ {t,w,z} := by
    intro he
    have hm : x ∈ ({t,w,z} : link) := by rw [← he]; simp
    simp [tx.symm,xw,xz] at hm
  have nw : ({y,r,w} : link) ≠ {t,w,z} := by
    intro he
    have hm : y ∈ ({t,w,z} : link) := by rw [← he]; simp
    simp [ty.symm,yw,yz] at hm
  have ft : Handled H V T t :=
    s.handle hv ktrx ktwz (by simp) (by simp) nt h.tr h.wt.rev rw
      (by simp [V]) (by simp [V]) (Or.inr ⟨a,by simp [T],ha⟩)
  have fr : Handled H V T r :=
    s.handle hv kyrw ktrx (by simp) (by simp) nr h.tr.rev h.rx tx
      (by simp [V]) (by simp [V]) (Or.inr ⟨a,by simp [T],ha.rev⟩)
  have fx : Handled H V T x :=
    s.handle hv kxyz ktrx (by simp) (by simp) nx h.xy h.rx.rev yr
      (by simp [V]) (by simp [V]) (Or.inl (by simp [T]))
  have fy : Handled H V T y :=
    s.handle hv kxyz kyrw (by simp) (by simp) ny h.yz h.xy.rev xz.symm
      (by simp [V]) (by simp [V]) (Or.inr ⟨b,by simp [T],hb⟩)
  have fz : Handled H V T z :=
    s.handle hv kxyz ktwz (by simp) (by simp) nz h.yz.rev h.zw yw
      (by simp [V]) (by simp [V]) (Or.inr ⟨b,by simp [T],hb.rev⟩)
  have fw : Handled H V T w :=
    s.handle hv kyrw ktwz (by simp) (by simp) nw h.wt h.zw.rev tz
      (by simp [V]) (by simp [V]) (Or.inl (by simp [T]))
  have hc : IsTransversal H T := by
    apply s.close h.xyz (show x ∈ _ by simp) (show x ∈ V by simp [V])
    intro i hi
    simp only [V,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  refine (tau_le_card hc).trans ?_
  have h1 := Finset.card_insert_le x ({w,a,b} : link)
  have h2 := Finset.card_insert_le w ({a,b} : link)
  have h3 : ({a,b} : link).card ≤ 2 := Finset.card_le_two
  unfold T
  omega


theorem Frame.no_square (s : Frame H) : ¬ Square H := by
  intro sq
  obtain ⟨_,_,_,_,_,_,h⟩ := s.hex sq
  have := h.cover s
  have := s.root.large
  have := s.root.two_bound
  have bad := s.root.s
  unfold S Num.s Num.z at bad
  omega

#print axioms Frame.no_square
end PA757.Review.Psi.Rings

