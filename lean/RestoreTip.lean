import ReadBoth
/- Recovering the common centre in the direct case, including the possibility of one internal link.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {A B H K L R D : sys} {s t : Mini} {f g : ℕ → ℝ} {k l m n : ℕ}
  {u v w i j a b p q x y z : ℝ} {e r I : link} {d : ℝ → ℕ}

theorem tip_solution (res : Residual20 K) (sub : R ⊆ K) (lost : verts K \ verts R = {a,v})
    (dv : deg K v = 1) (l : FiveSides R A B (remark K R 0) z e r)
    (eq : linkDemands K R = FiveList z e r) (sizes : EightTen A B) :
    K = insert {a,v,z} (insert (insert a e) (insert (insert a r) R)) := by
  obtain ⟨d,hd,de⟩ := linkDemands_mem.mp (show ({z}:link) ∈ linkDemands K R by rw [eq];simp [FiveList])
  have dd := lost_one res.a.inA lost hd de
  have edge {s : link} (hs : s ∈ linkDemands K R) (card : s.card = 2) : insert a s ∈ K := by
    obtain ⟨i,hi,ie⟩ := linkDemands_mem.mp hs
    obtain ⟨w,hw,hin⟩ := lost_pair res.a.inA lost hi (by rwa [ie])
    rw [ie] at hin
    rcases Finset.mem_insert.mp hw with rfl|wh
    · exact hin ▸ (Finset.mem_sdiff.mp hi).1
    have iv : v ∈ i := by rw [hin,Finset.mem_singleton.mp wh];simp
    have id' := leaf_only dv (Finset.mem_sdiff.mp hi).1 iv
      (Finset.mem_sdiff.mp hd).1 (show v ∈ d by rw [dd];simp)
    rw [← id',de] at ie
    rw [← ie,Finset.card_singleton] at card
    omega
  apply Eq.symm
  refine Finset.eq_of_subset_of_card_le (Finset.insert_subset
    (dd ▸ (Finset.mem_sdiff.mp hd).1) (Finset.insert_subset
      (edge (by rw [eq];simp [FiveList]) l.he)
      (Finset.insert_subset (edge (by rw [eq];simp [FiveList]) l.hf) sub))) ?_
  have av := (triple_ne res.a.inA.1 (dd ▸ (Finset.mem_sdiff.mp hd).1 : ({a,v,z}:link) ∈ K)).1
  have ar : a ∉ verts R := (Finset.mem_sdiff.mp (show a ∈ verts K \ verts R by rw [lost];simp)).2
  have vr : v ∉ verts R := (Finset.mem_sdiff.mp (show v ∈ verts K \ verts R by rw [lost];simp)).2
  have sep : insert a e ≠ insert a r := by
    intro he
    have ee := congrArg (fun i : link => i.erase a) he
    have ae : a ∉ e := fun h => ar (l.sub h)
    have aa : a ∉ r := fun h => ar (l.swap.sub h)
    exact l.ne (by simpa [ae,aa] using ee)
  have main : ({a,v,z}:link) ∉ insert (insert a e) (insert (insert a r) R) := by
    intro h
    have hh : v ∈ verts (insert (insert a e) (insert (insert a r) R)) :=
      mem_verts_of_mem h (by simp)
    have ve : v ∉ e := fun h => vr (l.sub h)
    have vv : v ∉ r := fun h => vr (l.swap.sub h)
    simp [verts_insert,ve,vv,vr,av.symm] at hh
  rw [Finset.card_insert_of_notMem main,
    Finset.card_insert_of_notMem (show insert a e ∉ insert (insert a r) R by
      simp [sep,fresh_notMem ar (show a ∈ insert a e by simp)]),
    Finset.card_insert_of_notMem (fresh_notMem ar (show a ∈ insert a r by simp))]
  have := res.v.edges
  have := l.sides.m
  rcases sizes with ⟨u,w⟩|⟨u,w⟩ <;> have := u.edges <;> have := w.edges <;> omega

theorem on_right (h : FiveSides R A B d z e r) (s : Spans A B r) : ∃ p ∈ e, p ∈ verts B := by
  obtain ⟨x,xa,y,yb,eq⟩ := s
  by_contra! hn
  have sub : e ⊆ verts A := fun p hp => (h.sides.either (h.sub hp)).resolve_right (hn p hp)
  have cnt := h.count h.sides.sub
  rw [Finset.inter_eq_right.mpr sub,Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr h.za),
    h.he,Finset.card_singleton] at cnt
  have := weight_ge h.s h.sides.hb
  have w := h.sides.w d
  rw [h.w] at w
  have := Finset.card_pos.mpr (show (verts A ∩ r).Nonempty from
    ⟨x,Finset.mem_inter.mpr ⟨xa,by rw [eq];simp⟩⟩)
  omega

theorem on_either (h : FiveSides R A B d z e r) (xr : x ∈ r) (xb : x ∈ verts B)
    (ip : p ∈ e) : SplitBad A B z x p := by
  have low := h.lm p (h.sub ip) (h.mark ip)
  rcases h.sides.either (h.sub ip) with pa|pb
  · exact .inl ⟨pa,(deg_mono h.sides.sub _).trans low,h.onA ip xr xb⟩
  exact .inr ⟨pb,(deg_mono h.sides.rev.sub _).trans low,(h.onB ip xr).symm⟩

#print axioms tip_solution
end PA757.Review.Tables
