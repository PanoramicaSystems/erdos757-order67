import NewPins
/- Inserting a triple on separated low unavailable marks.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H : sys} {b : ℝ → ℕ} {e I : link} {x y z p q i j k : ℝ} {M : ℕ}

structure ColdSet (H : sys) (b : ℝ → ℕ) (I : link) : Prop where
  a : Allowed H
  c : Connected H
  s : Sufficient H b
  w : weight H b = 4
  sub : I ⊆ verts H
  pos : ∀ x, 0 < b x → x ∈ I
  low : ∀ x ∈ I, deg H x ≤ 2
  cold : ∀ x ∈ I, ¬ Available H x

structure Inserted (H : sys) (b : ℝ → ℕ) (e : link) (x y : ℝ) : Prop where
  new : e ∉ H
  allowed : Allowed (insert e H)
  c : Connected (insert e H)
  v : verts (insert e H) = verts H
  tau : tau (insert e H) = tau H + 1
  first : x ∈ e
  diff : x ≠ y
  second : y ∈ verts H
  sufficient : Sufficient (insert e H) (pins {x,y})
  bound : cost (insert e H) (pins {x,y}) ≤ cost H b - 606

theorem Inserted.high (h : Inserted H b e x y) (he : Prior M) (hm : H.card + 1 < M) :
    606 ≤ cost H b := by
  have := he.nonneg h.allowed h.sufficient (by rw [Finset.card_insert_of_notMem h.new]; omega)
  have := h.bound
  omega

namespace ColdSet
variable (r : ColdSet H b I)
include r

theorem grow (g : Marks H I) (hs : e ⊆ I) (h3 : e.card = 3)
    (f : F7Free (insert e H)) (non : ∃ z ∈ I, z ∉ e ∨ deg H z = 1) :
    e ∉ H ∧ Allowed (insert e H) ∧ Connected (insert e H) ∧ verts (insert e H) = verts H ∧
      tau (insert e H) = tau H + 1 := by
  have hn : e ∉ H := by
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < e.card by omega)
    exact fun h => g.sep x (hs hx) y (hs hy) ne (adj_iff_incident.mpr ⟨ne,e,h,hx,hy⟩)
  have hv := hs.trans r.sub
  have hc : Connected (insert e H) :=
    Linked.grow r.c hn (by rw [Finset.inter_eq_left.mpr hv]; omega)
  have heq : verts (insert e H) = verts H := by rw [verts_insert,Finset.union_eq_right.mpr hv]
  have ha : InA (insert e H) := by
    refine ⟨IsL3_insert g.linear h3 ?_,f⟩
    intro t ht
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have h₁ := Finset.mem_inter.mp hx
    have h₂ := Finset.mem_inter.mp hy
    exact Classical.byContradiction fun xy =>
      g.sep x (hs h₁.2) y (hs h₂.2) xy (adj_iff_incident.mpr ⟨xy,t,ht,h₁.1,h₂.1⟩)
  have hd : Subcubic (insert e H) := by
    intro x
    rw [deg_insert_fresh hn]
    split
    next h => have := r.low x (hs h); omega
    next => simpa using g.subcubic x
  have h0 : Noncubic (insert e H) := by
    obtain ⟨z,hz,hor⟩ := non
    refine ⟨z,heq.symm ▸ r.sub hz,?_⟩
    rw [deg_insert_fresh hn]
    have := r.low z hz
    split
    next h => have := hor.resolve_left (fun hn => hn h); omega
    next => omega
  refine ⟨hn,Allowed.of_connected ha hd h0 hc,hc,heq,le_antisymm ?_
    (insert_cold ha (fun _ h => r.cold _ (hs h)))⟩
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  obtain ⟨T,ht,_⟩ := exists_tauSet r.a.inA.edges_nonempty
  have ht' : IsTransversal (insert e H) (insert x T) := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|h
    · exact ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_insert_self _ _⟩⟩
    exact isTransversal_mono (Finset.subset_insert _ _) ht.1 f h
  exact (tau_le_card ht').trans ((Finset.card_insert_le _ _).trans (by rw [ht.2]))

theorem fourth (g : Marks H I) (h4 : I.card = 4) (hs : e ⊆ I) (h3 : e.card = 3)
    (f : F7Free (insert e H)) :
    ∃ x y, y ∈ I ∧ y ∉ e ∧ Inserted H b e x y := by
  have hne : ¬ I ⊆ e := fun h => by have := Finset.card_le_card h; omega
  obtain ⟨y,hy,hny⟩ := Finset.not_subset.mp hne
  obtain ⟨hn,a,c,hv,ht⟩ := r.grow g hs h3 f ⟨y,hy,Or.inl hny⟩
  have hI := Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hy,hs⟩)
    (by rw [Finset.card_insert_of_notMem hny]; omega)
  have sub : ∀ z, 0 < b z → z ∈ e ∨ z = y := by
    intro z hz
    have := r.pos z hz
    rw [← hI] at this
    exact (Finset.mem_insert.mp this).symm
  obtain ⟨x,hx,h⟩ := outer_pins r.s c (r.sub hy) hny (by omega) sub
  exact ⟨x,y,hy,hny,hn,a,c,hv,ht,hx,fun eq => hny (eq ▸ hx),r.sub hy,h,
    insert_cold_cost a.inA (hs.trans r.sub) (fun _ he => r.cold _ (hs he)) hn b r.w.ge x y⟩

theorem repeated (he : Prior M) (hm : H.card + 1 < M) (h : cost H b ≤ 605)
    (g : Marks H I) (h3 : I.card = 3) (hz : z ∈ I) (dz : deg H z = 1) :
    ¬ F7Free (insert I H) := by
  intro hF
  obtain ⟨hn,a,c,hv,ht⟩ := r.grow g (Finset.Subset.refl I) h3 hF ⟨z,hz,.inr dz⟩
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < I.card by omega)
  have h' : Inserted H b I x y :=
    ⟨hn,a,c,hv,ht,hx,ne,r.sub hy,side_pins r.s hx hy ne r.pos,
      insert_cold_cost a.inA r.sub r.cold hn b r.w.ge x y⟩
  have := h'.high he hm
  omega

theorem forbidden (g : Marks H I) (he : Prior M) (hm : H.card + 1 < M) (h : cost H b ≤ 605)
    (h4 : I.card = 4) (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : ¬ F7Free (insert {i,j,k} H) := by
  intro hF
  have hs := Finset.insert_subset_iff.mpr ⟨hi,Finset.insert_subset_iff.mpr
    ⟨hj,Finset.singleton_subset_iff.mpr hk⟩⟩
  obtain ⟨x,y,_,_,hh⟩ := r.fourth g h4 hs (Finset.card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩) hF
  have := hh.high he hm
  omega

end ColdSet
#print axioms ColdSet.fourth
#print axioms ColdSet.repeated
end PA757.Review.Psi
