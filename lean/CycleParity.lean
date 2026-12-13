module

public import CycleComponent

/-! Pan Arabica Systems. Parity excludes F7 when we join the two pairs by a fresh point. -/
@[expose] public section
open E757
namespace PA757.Cycles
variable {α : Type*} [DecidableEq α] {H : System α}
  {x y z w u v a b c d p q r t : α} {e f g : Finset α}

theorem Frame.two_three (s : Frame H) (he : {x,y,z} ∈ H)
    (dx : deg H x = 2) : deg H y + deg H z = 5 := by
  obtain ⟨u,v,h,o⟩ := s.label dx he (by simp)
  have hy : y ∈ ({u,x,v} : Finset α) := by rw [← h]; simp
  have hz : z ∈ ({u,x,v} : Finset α) := by rw [← h]; simp
  obtain ⟨hxy,hxz,hyz⟩ := triple_ne s.L he
  simp only [Finset.mem_insert,Finset.mem_singleton,hxy.symm,hxz.symm,false_or] at hy hz
  rcases hy with h1|h1 <;> rcases hz with h2|h2
  · exact (hyz (h1.trans h2.symm)).elim
  · rw [h1,h2,o.dx,o.db]
  · rw [h1,h2,o.db,o.dx]
  · exact (hyz (h1.trans h2.symm)).elim

/-- Every old edge has an even number of degree-two points. -/
theorem Frame.parity (s : Frame H) (he : {x,y,z} ∈ H) :
    deg H x + deg H y + deg H z = 7 ∨ deg H x + deg H y + deg H z = 9 := by
  rcases s.degs he (show x ∈ _ by simp) with dx|dx
  · have := s.two_three he dx
    omega
  rcases s.degs he (show y ∈ _ by simp) with dy|dy
  · have e' : {y,x,z} ∈ H := mem_of_perm he (by intro; tauto)
    have := s.two_three e' dy
    omega
  rcases s.degs he (show z ∈ _ by simp) with dz|dz
  · have e' : {z,x,y} ∈ H := mem_of_perm he (by intro; tauto)
    have := s.two_three e' dz
    omega
  omega

namespace Gap
theorem caseParity (j : Gap H x y z)
    (ha : {a,c,r} ∈ room H x y z) (hb : {a,d,t} ∈ room H x y z)
    (hc : {b,r,t} ∈ room H x y z) :
    (deg H b + deg H c + deg H d) % 2 = 1 := by
  have h1 := j.s.parity (rmSub _ _ _ _ ha)
  have h2 := j.s.parity (rmSub _ _ _ _ hb)
  have h3 := j.s.parity (rmSub _ _ _ _ hc)
  omega

abbrev joined (j : Gap H x y z) (w : α) :=
  insert {j.L.p,j.L.h,w} (insert {j.L.u,j.L.v,w} (room H x y z))

theorem freeF7 (j : Gap H x y z) (hw : w ∉ verts (room H x y z)) :
    F7Free (j.joined w) := by
  by_contra hn
  have dp := j.L.dp
  have dh := j.L.outside.db
  have du := j.L.du
  have dv := j.L.dv
  rcases gadget_cases j.allowed.inA.2 hw hn with h|h
  · obtain ⟨a,b,r,t,hab,ha,hb,hc,_,_,ht,_,_,_,_,_,_⟩ := h
    have h' := j.caseParity ha hb hc
    rcases hab with ⟨-,rfl⟩|⟨rfl,-⟩
    · omega
    · have eq := only_incident j.leafH.le ha (by simp) hb (by simp)
      have hu : j.L.u ∈ ({j.L.h,j.L.v,t} : Finset α) := by rw [eq]; simp
      simp [unequal_deg du dh, (triple_ne j.s.L j.L.far).2.2, ht.symm] at hu
  · obtain ⟨a,b,r,t,hab,ha,hb,hc,_⟩ := h
    have h' := j.caseParity ha hb hc
    rcases hab with ⟨-,rfl⟩|⟨-,rfl⟩ <;> omega
end Gap
end PA757.Cycles

