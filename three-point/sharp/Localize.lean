import Congruence

/-!
## Localization of nontrivial pair-sum equalities

Repetitions on either one side of the equality are allowed. Thus this
argument also localizes the original triples in the fixed graph.
-/
namespace Progression757.Chain
open Review757
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {X Y S T V : Finset ℕ} {x y z a b c d h k n : ℕ}

variable {i j k w : ℕ}

lemma internal (hi : i ∈ I) : pic a d i ∈ block a d :=
  Finset.mem_image.mpr ⟨i,by rw [data.2.1]; exact Finset.mem_union_left _ hi,rfl⟩

lemma cancelOld (u : Nat.Coprime 269 d) (hi : i ∈ I)
    (hy : y ∈ old X) (hz : z ∈ old X) (hw : w ∈ old X)
    (e : pic a d i + y = z+w) : False := by
  have q : pic a d i+y ≡ d*i+0 [MOD 269] := picMod.add (oldMod hy)
  rw [e] at q
  exact noInterior u hi (q.symm.trans ((oldMod hz).add (oldMod hw)))

lemma cancelPair (u : Nat.Coprime 269 d) (hi : i ∈ I) (hj : j ∈ I)
    (hy : y ∈ old X) (hw : w ∈ old X)
    (e : pic a d i + y = pic a d j + w) : pic a d i = pic a d j := by
  have q : pic a d i+y ≡ d*i+0 [MOD 269] := picMod.add (oldMod hy)
  rw [e] at q
  have t : d*i ≡ d*j [MOD 269] := q.symm.trans (picMod.add (oldMod hw))
  have eq := Nat.ModEq.cancel_left_of_coprime u t
  exact congrArg _ (eq.eq_of_lt_of_lt (ranges hi).2 (ranges hj).2)

lemma noSum (u : Nat.Coprime 269 d) (hi : i ∈ I) (hj : j ∈ I)
    (hz : z ∈ old X) (hw : w ∈ old X)
    (e : pic a d i + pic a d j = z+w) : False := by
  have q : pic a d i + pic a d j ≡ d*i + d*j [MOD 269] := picMod.add picMod
  rw [e,← Nat.mul_add] at q
  have m : d*(i+j) ≡ 0 [MOD 269] := q.symm.trans ((oldMod hz).add (oldMod hw))
  have := u.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp m)
  exact data.2.2.2.2.2.1 i hi j hj (Nat.mod_eq_zero_of_dvd this)

lemma touched (u : Nat.Coprime 269 d)
    (fx : x ∈ fresh a d) (hy : y ∈ step X a d) (hz : z ∈ step X a d)
    (hw : w ∈ step X a d) (e : x+y = z+w) (nz : x ≠ z) (nw : x ≠ w) :
    x ∈ block a d ∧ y ∈ block a d ∧ z ∈ block a d ∧ w ∈ block a d := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp fx
  refine ⟨internal hi,?_⟩
  rcases Finset.mem_union.mp hy with oy|fy
  · rcases Finset.mem_union.mp hz with oz|fz
    · rcases Finset.mem_union.mp hw with ow|fw
      · exact (cancelOld u hi oy oz ow e).elim
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp fw
      exact (nw (cancelPair u hi hk oy oz (by omega))).elim
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp fz
    rcases Finset.mem_union.mp hw with ow|fw
    · exact (nz (cancelPair u hi hj oy ow e)).elim
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp fw
    exact ⟨threeNew u hj hk hi oy e.symm,internal hj,internal hk⟩
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp fy
  refine ⟨internal hj,?_⟩
  rcases Finset.mem_union.mp hz with oz|fz
  · rcases Finset.mem_union.mp hw with ow|fw
    · exact (noSum u hi hj oz ow e).elim
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp fw
    exact ⟨threeNew u hi hj hk oz (by omega),internal hk⟩
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp fz
  refine ⟨internal hk,?_⟩
  rcases Finset.mem_union.mp hw with ow|fw
  · exact threeNew u hi hj hk ow e
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp fw
  exact internal hl

theorem localize (u : Nat.Coprime 269 d)
    (hx : x ∈ step X a d) (hy : y ∈ step X a d)
    (hz : z ∈ step X a d) (hw : w ∈ step X a d)
    (e : x+y = z+w) (nz : x ≠ z) (nw : x ≠ w) :
    (x ∈ old X ∧ y ∈ old X ∧ z ∈ old X ∧ w ∈ old X) ∨
    (x ∈ block a d ∧ y ∈ block a d ∧ z ∈ block a d ∧ w ∈ block a d) := by
  rcases Finset.mem_union.mp hx with ox|fx
  · rcases Finset.mem_union.mp hy with oy|fy
    · rcases Finset.mem_union.mp hz with oz|fz
      · rcases Finset.mem_union.mp hw with ow|fw
        · exact Or.inl ⟨ox,oy,oz,ow⟩
        obtain ⟨m,n,p,q⟩ := touched u fw hz hx hy (by omega) (by omega) (by omega)
        exact Or.inr ⟨p,q,n,m⟩
      obtain ⟨m,n,p,q⟩ := touched u fz hw hx hy e.symm (by omega) (by omega)
      exact Or.inr ⟨p,q,m,n⟩
    obtain ⟨m,n,p,q⟩ := touched u fy hx hz hw (by omega) (by omega) (by omega)
    exact Or.inr ⟨n,m,p,q⟩
  exact Or.inr (touched u fx hy hz hw e nz nw)

theorem localAP (u : Nat.Coprime 269 d)
    (hx : x ∈ step X a d) (hy : y ∈ step X a d) (hz : z ∈ step X a d)
    (xy : x < y) (e : x+z = 2*y) :
    (x ∈ old X ∧ y ∈ old X ∧ z ∈ old X) ∨
    (x ∈ block a d ∧ y ∈ block a d ∧ z ∈ block a d) := by
  rcases localize u hx hz hy hy (by omega) xy.ne xy.ne with ⟨mx,mz,my,_⟩|⟨mx,mz,my,_⟩
  · exact Or.inl ⟨mx,my,mz⟩
  exact Or.inr ⟨mx,my,mz⟩

end Progression757.Chain
