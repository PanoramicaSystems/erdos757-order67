import MidTwo
/- Compatibility off a support with a degree-two corner.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem Regular.corner_ok (h : Regular H M) (he : Prior M) (i : LocalInput)
    (edge : e ∈ H) (xe : x ∈ e) (ye : y ∈ e) (dx : deg H x = 1)
    (dy : deg H y = 2) (hz : z ∈ verts H) (dz : deg H z ≤ 2) (off : z ∉ e) :
    ¬ Incomp H y z := by
  intro bad
  have xy : x ≠ y := by intro eq; rw [eq] at dx;omega
  have eq := h.one_partner he i dy (mem_verts_of_mem edge xe) hz
    (by omega) dz
    (leaf_incomp dx edge xe ye xy).symm bad
  exact off (eq ▸ xe)

theorem Regular.leaf_ok (h : Regular H M) (he : Prior M) (i : LocalInput)
    (edge : e ∈ H) (xe : x ∈ e) (ye : y ∈ e) (dx : deg H x = 1)
    (dy : deg H y = 2) (hz : z ∈ verts H) (dz : deg H z ≤ 2) (off : z ∉ e) :
    ¬ Incomp H x z := by
  intro bad
  have a := h.a
  have c := h.c
  have v := h.v
  have m := h.m
  have l := he.light i.atom (M+1)
  have hx := mem_verts_of_mem edge xe
  have hy := mem_verts_of_mem edge ye
  have xy : x ≠ y := by intro eq;rw [eq] at dx;omega
  have xz := (h.avail he _ hx).ne_of_incomp bad
  have yz : y ≠ z := fun eq => off (eq ▸ ye)
  obtain ⟨f,hf,yf,zf⟩ := h.adjacent he i hx hy hz (by omega) dy.le dz yz
    (leaf_incomp dx edge xe ye xy) bad
  have ne : e ≠ f := fun eq => off (eq.symm ▸ zf)
  have two : deg H z = 2 := by
    have := one_le_deg hz
    by_contra n
    exact Finset.disjoint_left.mp (l.separated he a c (by omega) (by omega)
      (by omega) edge hf ne xe zf dx (by omega)) ye yf
  have hy' := two_edges_isolated dy.le edge hf ye yf ne xe zf xy.symm yz
  have pos : 1 ≤ (isolates H {x,z}).card := Finset.card_pos.mpr ⟨y,hy'⟩
  have sp := del_ssubset (pair_subset hx hz) (by simp)
  have cost0 := cost_pair a.inA hx hz xz 0
  simp only [Pi.zero_apply,Nat.cast_zero] at cost0
  have val0 : cost H 0 + 90 ≤ 102 := v
  have := incomp_del_le a.inA xz bad
  have := Finset.card_lt_card sp
  have := deleted he a c (by omega) (pair_subset hx hz) (by simp)
  have iso : (isolates H {x,z}).card = 1 := by omega
  have removed := removed_count (pair_subset hx hz)
  rw [Finset.card_pair xz,iso] at removed
  apply (h.avail he _ hx).not_meet_links a.inA (del_pair_subset H x z)
  apply l.low_cost he (a.mono sp.1) (c.remark sp) (by omega) (by omega) (by omega)
    (linkDemands_marks 0)
  intro g hg
  obtain ⟨g,hgg,rfl⟩ := linkDemands_mem.mp hg
  have gH := (Finset.mem_sdiff.mp hgg).1
  have hg3 := a.inA.1.card3 _ gH
  by_contra no
  have sub : g ⊆ verts H \ verts (del H {x,z}) := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨mem_verts_of_mem gH hp,fun hy =>
      no ⟨p,Finset.mem_inter.mpr ⟨hp,hy⟩⟩⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have p := removed_subset (pair_subset hx hz)
  rw [← eq] at p
  have xg := p (show x ∈ ({x,z}:link) by simp)
  have zg := p (show z ∈ ({x,z}:link) by simp)
  exact off (leaf_only dx edge xe gH xg ▸ zg)

#print axioms Regular.leaf_ok
end PA757.Review.Psi
