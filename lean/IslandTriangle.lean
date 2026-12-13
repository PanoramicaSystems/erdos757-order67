import IslandMove
/- A triangle off a common edge cannot have three incompatible contacts.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

variable {v w : ℝ}

theorem Island.adj (r : Island H A M u v w) (p : Share A u v) (q : Share A u w)
    (s : Share A v w) : ({u,v,w}:link) ∈ A := by
  by_contra no
  obtain ⟨e,he,ue,ve⟩ := p
  obtain ⟨f,hf,uf,wf⟩ := q
  obtain ⟨g,hg,vg,wg⟩ := s
  have a := r.a
  have one : w ∉ e := fun we => no (by
    rw [tri_eq_of_subset (a.inA.1.card3 _ he) ue ve we r.ne.1 r.ne.2.1 r.ne.2.2]
    exact he)
  have ef : e ≠ f := fun h => one (h.symm ▸ wf)
  have eg : e ≠ g := fun h => one (h.symm ▸ wg)
  have fg : f ≠ g := fun h => no (by
    rw [tri_eq_of_subset (a.inA.1.card3 _ hf) uf (h.symm ▸ vg) wf r.ne.1 r.ne.2.1 r.ne.2.2]
    exact hf)
  have hi := two_edges_isolated r.dw hf hg wf wg fg uf vg r.ne.2.1.symm r.ne.2.2.symm
  have iso := Finset.card_pos.mpr (show (isolates A {u,v}).Nonempty from ⟨w,hi⟩)
  have du := two_le_deg he hf ue uf ef
  have dv := two_le_deg he hg ve vg eg
  let T := del A {u,v}
  have sub : T ⊂ A := del_ssubset (pair_subset r.hu r.hv) (by simp)
  have m := (Finset.card_lt_card sub).trans r.side.lt
  have le := (Narrow.pair (show Share A u v from ⟨e,he,ue,ve⟩)).incomp
    a.inA r.hu r.hv r.ne.1 r.uv
  have l := r.cheap
  have pos := r.base.prior.nonneg (a.mono sub.1) (r.c.remark sub) m
  have price : cost T (remark A T 0) ≤ 5 := by unfold T;omega
  have gone : (verts A \ verts T).card ≤ 3 := by
    rw [removed_count (pair_subset r.hu r.hv),Finset.card_pair r.ne.1]
    unfold T at pos
    omega
  apply (r.av _ r.hu).not_meet_links a.inA (del_pair_subset A u v)
  apply r.base.light.low_cost r.base.prior (a.mono sub.1) (r.c.remark sub) m (by omega)
    (by omega) (linkDemands_marks 0)
  intro i h
  obtain ⟨k,hk,rfl⟩ := linkDemands_mem.mp h
  have ka := (Finset.mem_sdiff.mp hk).1
  by_contra empty
  have ss : k ⊆ verts A \ verts T := fun x hx => Finset.mem_sdiff.mpr
    ⟨mem_verts_of_mem ka hx,fun ht => empty ⟨x,Finset.mem_inter.mpr ⟨hx,ht⟩⟩⟩
  have eq := Finset.eq_of_subset_of_card_le ss (by rw [a.inA.1.card3 _ ka];exact gone)
  have mon := removed_subset (pair_subset r.hu r.hv)
  have hu : u ∈ k := by rw [eq];exact mon (by simp)
  have hv : v ∈ k := by rw [eq];exact mon (by simp)
  have hw : w ∈ k := by rw [eq];exact (Finset.mem_sdiff.mp hi).1
  apply no
  rw [tri_eq_of_subset (a.inA.1.card3 _ ka) hu hv hw r.ne.1 r.ne.2.1 r.ne.2.2]
  exact ka

theorem Challenge.patch (h : Challenge H M) (sub : T ⊂ H) (w : (border H T).card ≤ 3) :
    52 ≤ val T := by
  rcases T.eq_empty_or_nonempty with eq|ne
  · have hj := J_le (H:=T)
    rw [val_eq,eq,tau_empty]
    rw [eq] at hj
    simp [verts] at hj ⊢
  exact h.border52 sub ne w

#print axioms Island.adj
end PA757.Review.Psi
