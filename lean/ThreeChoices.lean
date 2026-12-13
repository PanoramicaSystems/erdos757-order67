import Cheap
/- The three contacts admit both an incompatible pair and a compatible pair.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem Cheap.incompatible (r : Cheap H A B I M) :
    ∃ x ∈ I, ∃ y ∈ I, Incomp A x y := by
  by_contra! no
  have positive := Finset.card_pos.mp (show 0 < I.card by rw [r.count];decide)
  obtain ⟨x,hx,least⟩ := Finset.exists_min_image I (deg B) positive
  obtain ⟨y,z,xy,xz,yz,eq⟩ := exists_eq_triple r.count hx
  have hy : y ∈ I := by rw [eq];simp
  have hz : z ∈ I := by rw [eq];simp
  let G := del B {x}
  let b := remark B G (pins I)
  have a := r.rev.a
  have vx := r.rev.vertices hx
  have sub : G ⊆ B := del_subset _ _
  have size := Finset.card_le_card sub
  have cap := r.ceiling
  have mb := r.margins.2
  have m1 : B.card ≠ 1 := by have := r.mb;omega
  have vy : y ∈ verts G :=
    no_iso_min a.inA r.cb m1 vx (r.rev.vertices hy) xy (least y hy)
  have vz : z ∈ verts G :=
    no_iso_min a.inA r.cb m1 vx (r.rev.vertices hz) xz (least z hz)
  have p : 0 < b y := by
    unfold b
    rw [remark_apply vy]
    have := pins_pos.mpr hy
    omega
  have q : 0 < b z := by
    unfold b
    rw [remark_apply vz]
    have := pins_pos.mpr hz
    omega
  have bady : ¬ Available G y :=
    r.after r.zero (prescribe_pair_iff.mpr (no y hy x hx))
  have badz : ¬ Available G z :=
    r.after r.zero (prescribe_pair_iff.mpr (no z hz x hx))
  have e : cost G b ≤ 388 := by
    have := one_le_deg vx
    have := pins_pos.mpr hx
    have cut := cost_bad a.inA vx (r.cold_all hx) (pins I)
    dsimp only at cut
    unfold b G
    omega
  obtain ⟨C,hc,_,_,w,_⟩ := (r.base.light.bad_two r.base.prior (a.mono sub)
    (r.rev.s.remark sub) (r.rev.lm.remarkable a sub) (by omega) (by omega)
    vy vz yz p q bady badz).2 (by unfold b at e;omega)
  have ss := (isClosedIn_of_mem_comps hc).1.trans sub
  have := ((r.rev.marked.down sub).piece hc).three r.base
    (Finset.ssubset_of_subset_of_ssubset ss r.rev.strict) (nonempty_of_mem_comps hc)
  change weight C b = 2 at w
  unfold b at w
  omega

theorem Cheap.left (r : Cheap H A B I M) : LowRow A := by
  obtain ⟨x,hx,y,hy,ip⟩ := r.incompatible
  have := r.lowval
  exact r.base.prior.table r.base.i r.a r.ca r.lt.le (by omega)
    (.inr ⟨x,r.vertices hx,y,r.vertices hy,r.low hx,r.low hy,ip⟩)

structure Pick (H A B : sys) (I : link) (M : ℕ) (x y z : ℝ) : Prop extends Cheap H A B I M where
  eqI : I = {x,y,z}
  good : ¬ Incomp A x y
  ten : Vector A 10 7 4 → deg A z = 1

theorem Cheap.select (r : Cheap H A B I M) : ∃ x y z, Pick H A B I M x y z := by
  by_cases atom : Vector A 10 7 4
  · obtain ⟨p,hp,q,hq,ip⟩ := r.incompatible
    have dl := r.base.i.ten _ r.a r.ca atom _ (r.vertices hp) _ (r.vertices hq) ip
    obtain ⟨z,dz⟩ : ∃ z, deg A z = 1 := dl.elim (fun h => ⟨p,h⟩) (fun h => ⟨q,h⟩)
    have hz := r.leaf_contact dz
    obtain ⟨x,y,zx,zy,_,eq⟩ := exists_eq_triple r.count hz
    have hx : x ∈ I := by rw [eq];simp
    have hy : y ∈ I := by rw [eq];simp
    refine ⟨x,y,z,r,?_,?_,fun _ => dz⟩
    · ext t;simp only [eq,Finset.mem_insert,Finset.mem_singleton];tauto
    have only := (r.base.i.leaves _ r.a r.ca (.inl atom)).2
    intro ii
    rcases r.base.i.ten _ r.a r.ca atom _ (r.vertices hx) _ (r.vertices hy) ii with d|d
    · exact zx (only z dz x (Eligible.leaf d) |>.symm)
    exact zy (only z dz y (Eligible.leaf d) |>.symm)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < I.card by rw [r.count];decide)
  obtain ⟨y,z,_,_,_,eq⟩ := exists_eq_triple r.count hx
  have hy : y ∈ I := by rw [eq];simp
  have hz : z ∈ I := by rw [eq];simp
  have never : Vector A 10 7 4 → ∀ u, deg A u = 1 := fun ha => (atom ha).elim
  by_cases ip : Incomp A x y
  · by_cases iq : Incomp A x z
    · refine ⟨y,z,x,r,?_,?_,fun h => never h x⟩
      · ext t;simp only [eq,Finset.mem_insert,Finset.mem_singleton];tauto
      intro ir
      have := r.margins.1
      have := r.lowval
      have := r.base.light.incomp_three r.base.prior r.a r.ca r.margins.1 (by omega)
        (by omega) (r.vertices hx) (r.vertices hy) (r.vertices hz) (r.low hx) (r.low hy)
        (r.low hz) ip iq ir
      have := r.ma
      omega
    exact ⟨x,z,y,r,by ext t;simp only [eq,Finset.mem_insert,Finset.mem_singleton];tauto,iq,fun h => never h y⟩
  exact ⟨x,y,z,r,eq,ip,fun h => never h z⟩

#print axioms Cheap.select
end PA757.Review.Psi
