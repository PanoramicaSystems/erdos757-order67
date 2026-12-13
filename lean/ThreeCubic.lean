import Stems
/- Adapted from AtMostFrame. Ordinariness is needed only at the two specified points.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

theorem Challenge.meets (h : Challenge H M) (ord : ¬ Exceptional H M v)
    (dv : deg H v = 2) (first : ({v,a,b}:link) ∈ H) (second : ({v,c,d}:link) ∈ H)
    (ne : ({v,a,b}:link) ≠ {v,c,d}) (da : deg H a = 3) (dc : deg H c = 3) :
    (adjGraph H).Adj a c := by
  have ac : a ≠ c := by
    intro eq
    subst c
    exact ne (eq_of_two_common h.a.inA.1 first second (triple_ne h.a.inA.1 first).1
      (by simp) (by simp) (by simp) (by simp))
  by_contra no
  exact ord ⟨a,b,c,d,h,dv,first,second,ne,da,dc,fun sh => no (sh.adj ac)⟩

structure ThreeCubic (H : sys) (M : ℕ) (v a b c d : ℝ) : Prop where
  h : Challenge H M
  ord : ¬ Exceptional H M v
  first : ({v,a,b} : link) ∈ H
  second : ({v,c,d} : link) ∈ H
  ne : ({v,a,b} : link) ≠ {v,c,d}
  dv : deg H v = 2
  da : deg H a = 3
  db : deg H b = 3
  dc : deg H c = 3

namespace ThreeCubic

variable (h : ThreeCubic H M v a b c d)

include h in
theorem flip : ThreeCubic H M v b a c d := by
  refine ⟨h.h,h.ord,mem_of_perm h.first (by intro; tauto),h.second,
    ?_,h.dv,h.db,h.da,h.dc⟩
  rw [Finset.pair_comm b a]
  exact h.ne

include h in
theorem split (hx : x ∈ ({v,c,d} : link)) (hv : x ≠ v) :
    x ∉ ({v,a,b} : link) :=
  fun he => h.ne (eq_of_two_common h.h.a.inA.1 h.first h.second hv
    he (by simp) hx (by simp))

include h in
theorem d_out : d ∉ ({v,a,b} : link) :=
  h.split (by simp) (triple_ne h.h.a.inA.1 h.second).2.1.symm

include h in
theorem c_out : c ∉ ({v,a,b} : link) :=
  h.split (by simp) (triple_ne h.h.a.inA.1 h.second).1.symm

include h in
theorem a_out : a ∉ ({v,c,d} : link) :=
  fun hh => h.split hh (triple_ne h.h.a.inA.1 h.first).1.symm (by simp)

include h in
theorem ac : (adjGraph H).Adj a c := h.h.meets h.ord h.dv h.first h.second h.ne h.da h.dc

include h in
theorem deg_a : deg (del H {c}) a = 2 := by
  obtain ⟨ca,e,he,hc,ha⟩ := adj_iff_incident.mp h.ac.symm
  have d := Cross.incident_deg h.h.a.inA he hc ha ca
  have da := h.da
  omega

include h in
theorem arms : Stems H (del H {c}) v a b M := by
  have hc := h.h.peel h.dc
  have dv := Cross.incident_deg h.h.a.inA h.second (by simp) (by simp)
    (triple_ne h.h.a.inA.1 h.second).1.symm
  have dv' := h.dv
  exact ⟨hc,Finset.mem_filter.mpr
      ⟨h.first,Finset.disjoint_singleton_right.mpr h.c_out⟩,by omega,h.deg_a,h.flip.deg_a⟩

include h in
theorem d_in : d ∈ verts (del H {c}) := by
  rw [h.h.after_one]
  exact Finset.mem_erase.mpr ⟨(triple_ne h.h.a.inA.1 h.second).2.2.symm,
    mem_verts_of_mem h.second (by simp)⟩

include h in
theorem deg_d : deg H d = deg (del H {c}) d + 1 :=
  Cross.incident_deg h.h.a.inA h.second (by simp) (by simp)
    (triple_ne h.h.a.inA.1 h.second).2.2

include h in
theorem incidence (dd : deg H d = 3) (hf : f ∈ del H {c}) (haf : a ∈ f)
    (hne : ({v,a,b} : link) ≠ f) : d ∈ f := by
  have heq : ({v,d,c} : link) = {v,c,d} := by rw [Finset.pair_comm d c]
  have had := h.h.meets h.ord h.dv h.first (show ({v,d,c} : link) ∈ H by rw [heq]; exact h.second)
    (by rw [heq]; exact h.ne) h.da dd
  obtain ⟨_,e,he,hae,hde⟩ := adj_iff_incident.mp had
  have hnc : c ∉ e := by
    intro hce
    exact h.a_out ((eq_of_two_common h.h.a.inA.1 he h.second
      (triple_ne h.h.a.inA.1 h.second).2.2 hce hde (by simp) (by simp)) ▸ hae)
  have hek : e ∈ del H {c} := Finset.mem_filter.mpr ⟨he,Finset.disjoint_singleton_right.mpr hnc⟩
  rcases eq_of_two_of_deg h.deg_a.le h.arms.edge hf (by simp) haf hne hek hae with he'|he'
  · exact (h.d_out (he' ▸ hde)).elim
  exact he' ▸ hde

include h in
theorem two (u : Stripped H (del H {c}) F v a b f g M) : deg H d = 2 := by
  have d1 := h.deg_d
  have d2 := one_le_deg h.d_in
  have d3 := h.h.a.subcubic d
  by_contra hn
  have dd : deg H d = 3 := by omega
  have hf := h.incidence dd u.cut.edges.2.1 u.af u.cut.distinct.1
  have hg := h.flip.incidence dd u.cut.edges.2.2 u.bg
    (by rw [Finset.pair_comm b a]; exact u.cut.distinct.2.1)
  exact u.forbidden (by omega) hf hg h.d_out

include h in
theorem c_edges (he : e ∈ H) (hc : c ∈ e) : a ∈ e ∨ b ∈ e ∨ d ∈ e := by
  obtain ⟨_,f,hf,haf,hcf⟩ := adj_iff_incident.mp h.ac
  obtain ⟨_,g,hg,hbg,hcg⟩ := adj_iff_incident.mp h.flip.ac
  have hfg : f ≠ g := by
    intro eq
    exact h.c_out ((eq_of_two_common h.h.a.inA.1 hf h.first
      (triple_ne h.h.a.inA.1 h.first).2.2 haf (eq.symm ▸ hbg) (by simp) (by simp)) ▸ hcf)
  have hf' : f ≠ {v,c,d} := fun eq => h.a_out (eq ▸ haf)
  have hg' : g ≠ {v,c,d} := fun eq => h.flip.a_out (eq ▸ hbg)
  rcases eq_of_three_of_deg h.dc.le hf hg h.second hcf hcg (by simp) hfg hf' hg' he hc with
    eq|eq|eq
  · exact Or.inl (eq.symm ▸ haf)
  · exact Or.inr (Or.inl (eq.symm ▸ hbg))
  exact Or.inr (Or.inr (by rw [eq]; simp))

include h in
theorem unavailable (u : Stripped H (del H {c}) (del (del H {c}) {a,b}) v a b f g M) :
    ¬ Available (del (del H {c}) {a,b}) d := by
  rintro ⟨T,hT,hdt⟩
  have hh : IsTransversal H ({a,b} ∪ T) := by
    intro e he
    by_cases hc : c ∈ e
    · rcases h.c_edges he hc with ha|hb|hd
      · exact ⟨a,Finset.mem_inter.mpr ⟨ha,by simp⟩⟩
      · exact ⟨b,Finset.mem_inter.mpr ⟨hb,by simp⟩⟩
      exact ⟨d,Finset.mem_inter.mpr ⟨hd,Finset.mem_union_right _ hdt⟩⟩
    exact transversal_del_extend hT.1 _ (Finset.mem_filter.mpr
      ⟨he,Finset.disjoint_singleton_right.mpr hc⟩)
  have ht := (tau_le_card hh).trans (Finset.card_union_le _ _)
  rw [Finset.card_pair (triple_ne h.h.a.inA.1 h.first).2.2,hT.2,
    (h.h.peel h.dc).tau_eq,u.cut.drop] at ht
  omega

include h in
theorem end_low (dd : deg H d = 2) (he : ({d,r,s} : link) ∈ del H {c}) :
    deg (del H {c}) r ≤ 2 := by
  have hm := del_subset _ _ he
  have hnc : c ∉ ({d,r,s} : link) :=
    Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp he).2
  by_cases dr : deg H r = 3
  · have he' : ({d,c,v} : link) ∈ H := mem_of_perm h.second (by intro;tauto)
    have hne : ({d,r,s} : link) ≠ {d,c,v} := fun eq =>
      hnc (by rw [eq];simp)
    have nd : ¬ Exceptional H M d := by
      intro bad
      have := bad.cubic ⟨_,h.second,by simp,by simp⟩ (triple_ne h.h.a.inA.1 h.second).2.1
      have := h.dv
      omega
    obtain ⟨cr,e,he,hc,hr⟩ := adj_iff_incident.mp (h.h.meets nd dd hm he' hne dr h.dc).symm
    have hd := Cross.incident_deg h.h.a.inA he hc hr cr
    omega
  have d1 := h.h.a.subcubic r
  have d2 := PA757.deg_mono (del_subset H {c}) r
  omega

end ThreeCubic

/-- After the corner deletion, d is unavailable. In K the three exit
edges f,g,drs include the only two other incidences of a,b and the only
one at d. The two terminals r,s have degree at most two in K. -/
structure Passage (H K F : sys) (v a b d r s : ℝ) (f g : link) (M : ℕ) : Prop where
  u : Stripped H K F v a b f g M
  edge : ({d,r,s} : link) ∈ F
  dd : deg K d = 1
  dr : deg K r ≤ 2
  ds : deg K s ≤ 2
  bad : ¬ Available F d

theorem ThreeCubic.exit (h : ThreeCubic H M v a b c d) :
    ∃ F f g r s, Passage H (del H {c}) F v a b d r s f g M := by
  obtain ⟨f,g,u⟩ := h.arms.core
  have hx := u.survives h.d_in h.d_out
  obtain ⟨e,he,hde⟩ := in_verts_iff.mp hx
  obtain ⟨r,s,_,_,_,heq⟩ := exists_eq_triple (u.allowed.inA.1.card3 _ he) hde
  subst e
  have hk := u.cut.sub.1 he
  have dd := h.two u
  refine ⟨_,f,g,r,s,u,he,by have := h.deg_d; omega,h.end_low dd hk,?_,h.unavailable u⟩
  exact h.end_low (s := r) dd (mem_of_perm hk (by intro; tauto))


#print axioms ThreeCubic.exit
end PA757.Review.Psi
