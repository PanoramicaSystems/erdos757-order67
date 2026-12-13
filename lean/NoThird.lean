import ThroughLeaf
/- Adapted from AtMostEnds and AtMost, using the new insertion theorem.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

open PA757.AtMost
namespace Passage

variable (h : Passage H K F v a b d r s f g M)

include h in
theorem hd : d ∈ verts F := mem_verts_of_mem h.edge (by simp)

include h in
theorem d1 : deg F d = 1 :=
  le_antisymm ((PA757.deg_mono h.u.cut.sub.1 d).trans h.dd.le) (one_le_deg h.hd)

include h in
theorem no_d : d ∉ verts (K \ F) := by
  rw [← deg_mem_iff]
  have ht := deg_split h.u.cut.sub.1 d
  rw [h.dd,h.d1] at ht
  omega

include h in
theorem outside (hx : x ∈ verts F) : x ∉ ({v,a,b} : link) :=
  fun hm => (Finset.mem_sdiff.mp (h.u.cut.gone hm)).2 hx

include h in
theorem terminals (he : e ∈ K \ F) (hi : i ∈ e) (hi0 : i ∈ ({v,a,b} : link))
    (hne : e ≠ {v,a,b}) :
    ∃ p q, e = {i,p,q} ∧ p ≠ q ∧ p ∈ verts F ∧ q ∈ verts F := by
  have heK := (Finset.mem_sdiff.mp he).1
  have aux : ∀ t ∈ e, i ≠ t → t ∈ verts F := by
    intro t ht hn
    apply h.u.survives (mem_verts_of_mem heK ht)
    intro hh
    exact hne (eq_of_two_common h.u.arms.allowed.inA.1 heK h.u.arms.edge hn hi ht hi0 hh)
  obtain ⟨p,q,ip,iq,pq,eq⟩ := exists_eq_triple (h.u.arms.allowed.inA.1.card3 e heK) hi
  exact ⟨p,q,eq,pq,aux p (by rw [eq];simp) ip,aux q (by rw [eq];simp) iq⟩

include h in
theorem extra (x y : ℝ) : ∃ z ∈ verts F, z ≠ d ∧ z ≠ x ∧ z ≠ y ∧ 0 < remark K F 0 z := by
  have n := h.u.cut.contacts h.u.arms.allowed.inA
  rw [h.u.gone,Finset.sdiff_self,Finset.card_empty,Nat.add_zero] at n
  have hn : ¬ anchors F (remark K F 0) ⊆ ({x,y} : link) := by
    intro sub
    have hx := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_singleton] at hx
    omega
  obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp hn
  obtain ⟨hz,mz⟩ := mem_anchors.mp hz
  simp only [Finset.mem_insert, Finset.mem_singleton,not_or] at hz'
  refine ⟨z,hz,?_,hz'.1,hz'.2,mz⟩
  intro zd
  rw [remark_apply hz, Pi.zero_apply, Nat.zero_add,deg_mem_iff] at mz
  exact h.no_d (zd ▸ mz)

include h in
theorem low (hx : x ∈ verts F) (mx : 0 < remark K F 0 x) : deg F x ≤ 2 := by
  have hcut := deg_split h.u.cut.sub.1 x
  have h3 := h.u.arms.allowed.subcubic x
  rw [remark_apply hx,Pi.zero_apply,Nat.zero_add] at mx
  omega

include h in
theorem drF : deg F r ≤ 2 := (PA757.deg_mono h.u.cut.sub.1 r).trans h.dr

include h in
theorem dsF : deg F s ≤ 2 := (PA757.deg_mono h.u.cut.sub.1 s).trans h.ds

include h in
theorem bridge (he : e ∈ K \ F) (hi : i ∈ e) (hi0 : i ∈ ({v,a,b} : link))
    (hne : e ≠ {v,a,b}) (hr : r ∉ e) (hs : s ∉ e) :
    ∃ x ∈ e, AtMost.Bridge F d r s x := by
  obtain ⟨p,q,eq,pq,hp,hq⟩ := h.terminals he hi hi0 hne
  have hpe : p ∈ e := by rw [eq];simp
  have hqe : q ∈ e := by rw [eq];simp
  have mp := Stripped.marked hp he hpe
  have mq := Stripped.marked hq he hqe
  have nd : d ∉ e := fun hd => h.no_d (mem_verts_of_mem he hd)
  have dp : d ≠ p := fun eq => nd (eq.symm ▸ hpe)
  have dq : d ≠ q := fun eq => nd (eq.symm ▸ hqe)
  obtain ⟨z,hz,zd,zp,zq,mz⟩ := h.extra p q
  have sep : ∀ u ∈ F, (p ∈ u → q ∉ u) ∧ (d ∈ u → p ∉ u ∧ q ∉ u) := by
    intro u hu
    constructor
    · intro pu qu
      have h' := eq_of_two_common h.u.arms.allowed.inA.1 (Finset.mem_sdiff.mp he).1
        (h.u.cut.sub.1 hu) pq hpe hqe pu qu
      exact (Finset.mem_sdiff.mp he).2 (h'.symm ▸ hu)
    intro du
    rw [leaf_only h.d1 h.edge (by simp) hu du]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨⟨dp.symm,fun eq => hr (eq ▸ hpe),fun eq => hs (eq ▸ hpe)⟩,
      ⟨dq.symm,fun eq => hr (eq ▸ hqe),fun eq => hs (eq ▸ hqe)⟩⟩
  have hn := h.u.add_leaf_forces h.hd h.d1 h.bad hp hq pq dp dq
    mp mq (h.low hp mp) (h.low hq mq) (h.u.cut.bad p (mem_anchors.mpr ⟨hp,mp⟩))
    (h.u.cut.bad q (mem_anchors.mpr ⟨hq,mq⟩)) hz zd zp zq mz sep
  obtain ⟨x,hx,hb⟩ := bridge_of_copy h.u.allowed.inA h.edge h.d1 h.drF h.dsF pq hn
  exact ⟨x,hx.elim (fun eq => eq.symm ▸ hpe) (fun eq => eq.symm ▸ hqe),hb⟩

include h in
theorem protected_point (dx : deg K x ≤ 2) (dx' : 2 ≤ deg F x) : x ∉ verts (K \ F) := by
  rw [← deg_mem_iff]
  have := deg_split h.u.cut.sub.1 x
  omega

include h in
theorem either :
    (r ∉ f ∧ s ∉ f) ∨ (r ∉ g ∧ s ∉ g) := by
  have hr := mem_verts_of_mem h.edge (show r ∈ _ by simp)
  have hs := mem_verts_of_mem h.edge (show s ∈ _ by simp)
  have hf : f ∈ K \ F := by rw [h.u.cut.lost]; simp
  have hg : g ∈ K \ F := by rw [h.u.cut.lost]; simp
  have dr := one_le_deg hr
  have ds := one_le_deg hs
  have cond : 2 ≤ deg F r ∨ 2 ≤ deg F s := by
    by_contra! hn
    exact h.bad (pendant_available h.u.allowed.inA h.edge (by omega) (by omega))
  rcases cond with hr'|hs'
  · have nr := h.protected_point h.dr hr'
    by_cases hsf : s ∈ f
    · exact Or.inr ⟨fun hg' => nr (mem_verts_of_mem hg hg'),
        fun hsg => h.u.forbidden h.ds hsf hsg (h.outside hs)⟩
    exact Or.inl ⟨fun hf' => nr (mem_verts_of_mem hf hf'),hsf⟩
  have ns := h.protected_point h.ds hs'
  by_cases hrf : r ∈ f
  · exact Or.inr ⟨fun hrg => h.u.forbidden h.dr hrf hrg (h.outside hr),
      fun hg' => ns (mem_verts_of_mem hg hg')⟩
  exact Or.inl ⟨hrf,fun hf' => ns (mem_verts_of_mem hf hf')⟩

include h in
theorem impossible : False := by
  have hf : f ∈ K \ F := by rw [h.u.cut.lost]; simp
  have hg : g ∈ K \ F := by rw [h.u.cut.lost]; simp
  have left := h.bridge hf h.u.af (by simp) h.u.cut.distinct.1.symm
  have right := h.bridge hg h.u.bg (by simp) h.u.cut.distinct.2.1.symm
  have hb : ∃ x, AtMost.Bridge F d r s x := by
    rcases h.either with ⟨hr,hs⟩|⟨hr,hs⟩
    · obtain ⟨x,_,hx⟩ := left hr hs
      exact ⟨x,hx⟩
    obtain ⟨y,_,hy⟩ := right hr hs
    exact ⟨y,hy⟩
  obtain ⟨z,hz⟩ := hb
  have nr := h.protected_point h.dr (hz.contacts h.edge).1
  have ns := h.protected_point h.ds (hz.contacts h.edge).2
  obtain ⟨x,hxf,hx⟩ := left (fun hr => nr (mem_verts_of_mem hf hr))
    (fun hs => ns (mem_verts_of_mem hf hs))
  obtain ⟨y,hyg,hy⟩ := right (fun hr => nr (mem_verts_of_mem hg hr))
    (fun hs => ns (mem_verts_of_mem hg hs))
  have xy := hx.unique hy h.u.allowed.inA h.edge h.drF h.dsF
  have h2 := two_le_deg hf hg hxf (xy.symm ▸ hyg) h.u.cut.distinct.2.2
  have h2' := hx.degree
  have h3 := h.u.arms.allowed.subcubic x
  have h4 := deg_split h.u.cut.sub.1 x
  omega


end Passage

theorem Challenge.at_most (h : Challenge H M) (ord : ¬ Exceptional H M v)
    (dv : deg H v = 2) (first : ({v,a,b}:link) ∈ H) (second : ({v,c,d}:link) ∈ H)
    (ne : ({v,a,b}:link) ≠ {v,c,d}) (da : deg H a = 3) (dc : deg H c = 3) :
    deg H b ≠ 3 := by
  intro db
  have hh : ThreeCubic H M v a b c d := ⟨h,ord,first,second,ne,dv,da,db,dc⟩
  obtain ⟨_,_,_,_,_,p⟩ := hh.exit
  exact p.impossible

#print axioms Challenge.at_most
end PA757.Review.Psi
