import ArcPrice
/- CycleParity with exactly the ordinary degree-two points coloured.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys}
  {x y z w u v a b c d p q r t : ℝ} {e f g : link}


/- Value two means an ordinary point, three covers the exceptional and cubic points. -/
open scoped Classical in
noncomputable def tone (s : Frame H) (x : ℝ) : ℕ :=
  if deg H x = 2 ∧ ¬ Exceptional H s.M x then 2 else 3

theorem tone_three (s : Frame H) (dx : deg H x = 3) : tone s x = 3 := by simp [tone,dx]
theorem tone_low (s : Frame H) (o : Outer H x a b) : tone s a = 2 := by
  simp [tone,o.da,o.ordinary s]

theorem Frame.two_three (s : Frame H) (he : {x,y,z} ∈ H)
    (dx : tone s x = 2) : tone s y + tone s z = 5 := by
  have hx : deg H x = 2 ∧ ¬ Exceptional H s.M x := by
    unfold tone at dx
    split at dx <;> first | assumption | contradiction
  obtain ⟨u,v,h,o⟩ := s.label hx.2 hx.1 he (by simp)
  have hy : y ∈ ({u,x,v} : link) := by rw [← h]; simp
  have hz : z ∈ ({u,x,v} : link) := by rw [← h]; simp
  obtain ⟨hxy,hxz,hyz⟩ := triple_ne s.L he
  simp only [Finset.mem_insert,Finset.mem_singleton,hxy.symm,hxz.symm,false_or] at hy hz
  rcases hy with h1|h1 <;> rcases hz with h2|h2
  · exact (hyz (h1.trans h2.symm)).elim
  · rw [h1,h2,tone_three s o.dx,tone_low s o.flip]
  · rw [h1,h2,tone_low s o.flip,tone_three s o.dx]
  · exact (hyz (h1.trans h2.symm)).elim


theorem Frame.parity (s : Frame H) (he : {x,y,z} ∈ H) :
    tone s x + tone s y + tone s z = 7 ∨ tone s x + tone s y + tone s z = 9 := by
  by_cases dx : tone s x = 2
  · have := s.two_three he dx;omega
  by_cases dy : tone s y = 2
  · have := s.two_three (show {y,x,z} ∈ H from mem_of_perm he (by intro;tauto)) dy
    omega
  by_cases dz : tone s z = 2
  · have := s.two_three (show {z,x,y} ∈ H from mem_of_perm he (by intro;tauto)) dz
    omega
  have g : ∀ i, tone s i = 2 ∨ tone s i = 3 := by intro i;unfold tone;split <;> simp
  have := g x
  have := g y
  have := g z
  omega

namespace Gap
theorem caseParity (j : Gap H x y z)
    (ha : {a,c,r} ∈ room H x y z) (hb : {a,d,t} ∈ room H x y z)
    (hc : {b,r,t} ∈ room H x y z) :
    (tone j.s b + tone j.s c + tone j.s d) % 2 = 1 := by
  have h1 := j.s.parity (rmSub _ _ _ _ ha)
  have h2 := j.s.parity (rmSub _ _ _ _ hb)
  have h3 := j.s.parity (rmSub _ _ _ _ hc)
  omega

noncomputable abbrev joined (j : Gap H x y z) (w : ℝ) :=
  insert {j.L.p,j.L.h,w} (insert {j.L.u,j.L.v,w} (room H x y z))

theorem freeF7 (j : Gap H x y z) (hw : w ∉ verts (room H x y z)) :
    F7Free (j.joined w) := by
  by_contra hn
  have dp := j.L.dp
  have dh := j.L.outside.db
  have du := j.L.du
  have dv := j.L.dv
  have := tone_three j.s dp
  have := tone_low j.s j.L.outside.flip
  have := tone_three j.s du
  have := tone_three j.s dv
  rcases gadget_cases j.allowed.inA.2 hw hn with h|h
  · obtain ⟨a,b,r,t,hab,ha,hb,hc,_,_,ht,_,_,_,_,_,_⟩ := h
    have h' := j.caseParity ha hb hc
    rcases hab with ⟨-,rfl⟩|⟨rfl,-⟩
    · omega
    · have eq := only_incident j.leafH.le ha (by simp) hb (by simp)
      have hu : j.L.u ∈ ({j.L.h,j.L.v,t} : link) := by rw [eq]; simp
      simp [unequal_deg du dh, (triple_ne j.s.L j.L.far).2.2, ht.symm] at hu
  · obtain ⟨a,b,r,t,hab,ha,hb,hc,_⟩ := h
    have h' := j.caseParity ha hb hc
    rcases hab with ⟨-,rfl⟩|⟨-,rfl⟩ <;> omega
end Gap

#print axioms Gap.freeF7
end PA757.Review.Psi.Rings

