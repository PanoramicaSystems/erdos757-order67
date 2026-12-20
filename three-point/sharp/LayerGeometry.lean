import Localize
import FiniteCaps

/-! The sorted four-point test is preserved by the nine-point extension. -/
namespace Progression757.Chain
open Review757
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {X Y S T V : Finset ℕ} {x y z a b c d h k n : ℕ}

variable {i j k l : ℕ}

lemma Good.affine (g : Good X) (b : ℕ) (p : 0 < d) : Good (X.image (aff b d)) := by
  intro x hx y hy z hz w hw xy yz zw
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hw
  simp only [ne_eq,aff.sum b p,aff.ap b p]
  exact g i hi j hj k hk l hl ((aff.lt _ p).mp xy) ((aff.lt _ p).mp yz) ((aff.lt _ p).mp zw)

lemma endpoint (u : Nat.Coprime 269 d) (h : i ∈ O) (m : pic a d i ∈ old X) :
    i = 0 ∨ i = 269 := by
  rw [data.2.1] at h
  rcases Finset.mem_union.mp h with hi|hi
  · exact (Finset.disjoint_left.mp (separate u) m (Finset.mem_image.mpr ⟨i,hi,rfl⟩)).elim
  simpa using hi

lemma unitRange (h : i ∈ O) : i ≤ 269 := by
  rw [data.2.1] at h
  rcases Finset.mem_union.mp h with hi|hi
  · exact (ranges hi).2.le
  simp at hi
  omega

lemma exclusive (p : 0 < d) (u : Nat.Coprime 269 d)
    (hx : x ∈ block a d) (hy : y ∈ block a d) (hz : z ∈ block a d)
    (xy : x < y) (yz : y < z) (e : x+z = 2*y) :
    y ∉ old X ∧ ¬(x ∈ old X ∧ z ∈ old X) := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
  have ij := (aff.lt _ p).mp xy
  have jk := (aff.lt _ p).mp yz
  have := unitRange hk
  constructor
  · intro m
    have := endpoint u hj m
    omega
  rintro ⟨mx,mz⟩
  have := endpoint u hi mx
  have := endpoint u hk mz
  exact data.2.2.2.2.2.2 i hi j hj k hk ij jk ((aff.ap _ p).mp e) (by omega)

theorem State.nextGood (s : State X a d n) : Good (step X a d) := by
  have go : Good (old X) := s.geom.affine 0 (by decide)
  have gb : Good (block a d) := goodBlock.affine _ s.pos
  intro i hi j hj k hk l hl ij jk kl
  refine ⟨?_,?_,?_⟩
  · intro e
    rcases localize s.unit hi hl hj hk e ij.ne (by omega) with
        ⟨m,t,r,v⟩|⟨m,t,r,v⟩
    · exact (go i m j r k v l t ij jk kl).1 e
    exact (gb i m j r k v l t ij jk kl).1 e
  · intro e f
    rcases localAP s.unit hi hj hk ij e with ⟨m,r,v⟩|⟨m,r,v⟩
    · rcases localAP s.unit hi hk hl (by omega) f with ⟨u,w,t⟩|⟨u,w,t⟩
      · exact (go i m j r k v l t ij jk kl).2.1 e f
      exact (exclusive s.pos s.unit u w t (by omega) kl f).1 v
    rcases localAP s.unit hi hk hl (by omega) f with ⟨u,w,t⟩|⟨u,w,t⟩
    · exact (exclusive s.pos s.unit (X := X) m r v ij jk e).2 ⟨u,w⟩
    exact (gb i m j r k v l t ij jk kl).2.1 e f
  intro e f
  rcases localAP s.unit hj hk hl jk e with ⟨r,v,t⟩|⟨r,v,t⟩
  · rcases localAP s.unit hi hj hl ij f with ⟨m,u,w⟩|⟨m,u,w⟩
    · exact (go i m j r k v l t ij jk kl).2.2 e f
    exact (exclusive s.pos s.unit m u w ij (by omega) f).1 r
  rcases localAP s.unit hi hj hl ij f with ⟨m,u,w⟩|⟨m,u,w⟩
  · exact (exclusive s.pos s.unit (X := X) r v t jk kl e).2 ⟨u,w⟩
  exact (gb i m j r k v l t ij jk kl).2.2 e f

end Progression757.Chain
