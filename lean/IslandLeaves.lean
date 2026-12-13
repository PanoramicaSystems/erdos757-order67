import IslandTriangle
/- Shared support corners of leaves on a three-contact side are impossible.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

variable {v w : ℝ}

theorem Island.no_low_corner (r : Island H A M u v w) (many : A.card ≠ 1)
    (du : deg A u = 1) (dv : deg A v = 1)
    (he : e ∈ A) (hf : f ∈ A) (ue : u ∈ e) (vf : v ∈ f)
    (ze : z ∈ e) (zf : z ∈ f) (dz : deg A z = 2) : False := by
  let X : link := {z,u,v}
  let T := del A X
  let b := pins (border H A)
  have zn : z ∉ ({u,v}:link) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl) <;> omega
  have hx : X.card = 3 := by rw [Finset.card_insert_of_notMem zn,Finset.card_pair r.ne.1]
  have hz := mem_verts_of_mem he ze
  have sub : X ⊆ verts A := Finset.insert_subset_iff.mpr ⟨hz,pair_subset r.hu r.hv⟩
  have eq : T = del A {z} := by
    ext i
    simp only [T,X,del,Finset.mem_filter,Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
    constructor
    · exact fun h => ⟨h.1,h.2.1⟩
    rintro ⟨ha,zi⟩
    exact ⟨ha,zi,fun ui => zi (by rw [leaf_only du he ue ha ui];exact ze),
      fun vi => zi (by rw [leaf_only dv hf vf ha vi];exact zf)⟩
  have one : Narrow A X 1 := by
    have all : ∀ a ∈ X, Share A a z := by
      intro a ha
      simp only [X,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact Share.self hz
      · exact ⟨e,he,ue,ze⟩
      · exact ⟨f,hf,vf,zf⟩
    exact Narrow.one (fun _ h _ k => ⟨z,all _ h,all _ k⟩)
  have mark : 6 ≤ ∑ x ∈ X, (b x + deg A x) := by
    rw [Finset.sum_insert zn,Finset.sum_pair r.ne.1,du,dv,dz]
    have pu : 0 < b u := pins_pos.mpr r.first
    have pv : 0 < b v := pins_pos.mpr r.front.first
    omega
  have old : weight A b = 3 := r.side.w.trans r.card
  have me : (A \ del A X).card = 2 := by rw [show del A X = _ from eq,single_loss_eq,dz]
  have s := Finset.card_sdiff_add_card_eq_card (del_subset A X)
  have m := three_or_one r.a.inA r.c many
  have nt : T.Nonempty := Finset.card_pos.mp (by unfold T;omega)
  have wv := weight_del_le r.a.inA sub b
  have w : weight T (remark A T b) ≤ 3 := by unfold T;omega
  have bill := r.base.patch (Finset.ssubset_of_subset_of_ssubset (del_subset A X) r.sub)
    ((r.side.marked.down (del_subset A X)).bound.trans w)
  have h3 := ((r.side.marked.down (del_subset A X)).three r.base
    (Finset.ssubset_of_subset_of_ssubset (del_subset A X) r.sub) nt)
  have d : tau A = tau (del A X) + 1 := by rw [show del A X = _ from eq];exact (available_iff r.a.inA).mp (r.av _ hz)
  have cost' := one.cost_bound r.a.inA sub b
  dsimp only at cost'
  rw [cost_eq,cost_eq,old] at cost'
  have := r.cheap
  unfold b at cost' mark
  omega

theorem Island.separated (r : Island H A M u v w) (many : A.card ≠ 1)
    (du : deg A u = 1) (dv : deg A v = 1) : SepLeaves A u v := by
  intro e he ue f hf vf
  have ne : e ≠ f := by
    intro eq
    apply many
    rw [r.c.double_leaf r.a.inA he ue (eq.symm ▸ vf) r.ne.1 du dv,Finset.card_singleton]
  apply Finset.disjoint_left.mpr
  intro z ze zf
  have d := two_le_deg he hf ze zf ne
  have dz : deg A z = 3 := by
    have := r.a.subcubic z
    by_contra no
    exact r.no_low_corner many du dv he hf ue vf ze zf (by omega)
  have uz : u ≠ z := by intro eq;rw [eq] at du;omega
  have vz : v ≠ z := by intro eq;rw [eq] at dv;omega
  have iu := leaf_isolated du he ue ze uz
  have iv := leaf_isolated dv hf vf zf vz
  have two : 1 < (isolates A {z}).card := Finset.one_lt_card.mpr ⟨_,iu,_,iv,r.ne.1⟩
  have hz := mem_verts_of_mem he ze
  have sub := del_strict hz
  have l := (Finset.card_lt_card sub).trans r.side.lt
  have le := cost_one r.a.inA hz 0
  simp only [Pi.zero_apply,Nat.cast_zero] at le
  have hv : cost A 0 + 90 ≤ 145 := r.cheap
  have := (available_iff r.a.inA).mp (r.av _ hz)
  have := r.base.prior.nonneg (r.a.mono sub.1) (r.c.remark sub) l
  apply (r.av _ hz).not_meet_links r.a.inA (Finset.Subset.refl _)
  apply r.base.light.low_cost r.base.prior (r.a.mono sub.1) (r.c.remark sub) l
    (by omega) (by omega) (linkDemands_marks 0)
  intro g hg
  obtain ⟨g,hgg,rfl⟩ := linkDemands_mem.mp hg
  have hgm := (Finset.mem_sdiff.mp hgg).1
  by_contra hn
  have hsub : g ⊆ verts A \ verts (del A {z}) := fun p hp => Finset.mem_sdiff.mpr
    ⟨mem_verts_of_mem hgm hp,fun h => hn ⟨p,Finset.mem_inter.mpr ⟨hp,h⟩⟩⟩
  have hcount := removed_count (Finset.singleton_subset_iff.mpr hz)
  rw [Finset.card_singleton] at hcount
  have := r.a.inA.1.card3 _ hgm
  have eq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have ug : u ∈ g := eq.symm ▸ (Finset.mem_sdiff.mp iu).1
  have vg : v ∈ g := eq.symm ▸ (Finset.mem_sdiff.mp iv).1
  exact ne ((leaf_only du he ue hgm ug).symm.trans (leaf_only dv hf vf hgm vg))

#print axioms Island.separated
end PA757.Review.Psi
