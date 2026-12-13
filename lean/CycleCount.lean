module

public import CycleCover

/-! Pan Arabica Systems. Lower bounds on the size of the forced six-label configuration. -/
@[expose] public section
open E757
namespace PA757.Cycles
variable {α : Type*} [DecidableEq α] {H : System α}
  {x y z w u v a b c d p q r t : α} {e f g : Finset α}

theorem Arc.either (h : Arc H x a y) (k : Arc H z a w) :
    z = x ∨ z = y := by
  obtain ⟨b,o⟩ := h.left
  obtain ⟨c,u⟩ := h.right
  obtain ⟨d,v⟩ := k.left
  have ne := o.not_core h.dy h.ne (e := {y,a,c}) (by simp)
  rcases eq_of_two_of_deg h.da.le o.edge u.edge (by simp) (by simp) ne v.edge (by simp)
    with hn|hn
  · exact Or.inl (by
      by_contra hne
      exact o.not_core k.dx (Ne.symm hne) (e := {z,a,d}) (by simp) hn.symm)
  · exact Or.inr (by
      by_contra hne
      exact u.not_core k.dx (Ne.symm hne) (e := {z,a,d}) (by simp) hn.symm)

/-- At least six cubic and three degree-two points already suffice. -/
theorem Frame.count (s : Frame H)
    (h3 : 6 ≤ ((verts H).filter (fun v => deg H v = 3)).card)
    (h2 : 3 ≤ ((verts H).filter (fun v => deg H v = 2)).card) : 4 < tau H := by
  let C := (verts H).filter (fun v => deg H v = 3)
  let D := (verts H).filter (fun v => deg H v = 2)
  have hd : Disjoint C D := by
    rw [Finset.disjoint_left]
    intro v hc hh
    have h1 : deg H v = 3 := (Finset.mem_filter.mp hc).2
    have h2 : deg H v = 2 := (Finset.mem_filter.mp hh).2
    omega
  have hs : C ∪ D ⊆ verts H := Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum := Finset.sum_le_sum_of_subset hs (f := deg H)
  have hc : ∑ v ∈ C, deg H v = C.card * 3 := by
    rw [Finset.sum_congr rfl (g := fun _ => 3) (fun _ h => (Finset.mem_filter.mp h).2),
      Finset.sum_const, smul_eq_mul]
  have hb : ∑ v ∈ D, deg H v = D.card * 2 := by
    rw [Finset.sum_congr rfl (g := fun _ => 2) (fun _ h => (Finset.mem_filter.mp h).2),
      Finset.sum_const, smul_eq_mul]
  have hn := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd] at hn
  rw [Finset.sum_union hd,hc,hb,sum_deg_eq s.L] at hsum
  change 6 ≤ C.card at h3
  change 3 ≤ D.card at h2
  have hncomp := s.root.free.ncomp_eq_one s.root.allowed.inA
  have hneg := s.root.negative
  unfold U at hneg
  omega

theorem deg_filter {n : ℕ} (h : deg H x = n) (hp : 0 < n) :
    x ∈ (verts H).filter (fun v => deg H v = n) :=
  Finset.mem_filter.mpr ⟨mem_verts_of_deg_pos (h.symm ▸ hp),h⟩

theorem Hex.impossible (h : Hex H t r x y z w) (s : Frame H) : False := by
  obtain ⟨xy,xz,yz⟩ := triple_ne s.L h.xyz
  obtain ⟨yr,yw,rw⟩ := triple_ne s.L h.yrw
  obtain ⟨tr,tx,rx⟩ := triple_ne s.L h.trx
  obtain ⟨tw,tz,wz⟩ := triple_ne s.L h.twz
  obtain ⟨ty,rz,xw⟩ := h.far s
  apply (s.count ?_ ?_).not_ge (h.cover s)
  · have hs : ({t,r,x,y,z,w} : Finset α) ⊆
        (verts H).filter (fun v => deg H v = 3) := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨deg_filter h.tr.dx (by decide), deg_filter h.rx.dx (by decide),
        deg_filter h.xy.dx (by decide),deg_filter h.yz.dx (by decide),
        deg_filter h.zw.dx (by decide),deg_filter h.wt.dx (by decide)⟩
    apply le_trans _ (Finset.card_le_card hs)
    simp [Finset.card_insert_of_notMem, tr,tx,ty,tz,tw,rx,yr.symm,rz,rw,xy,xz,xw,yz,yw,wz.symm]
  · obtain ⟨a,ha⟩ := h.tr
    obtain ⟨b,hb⟩ := h.rx
    obtain ⟨c,hc⟩ := h.xy
    have ab : a ≠ b := by
      rintro rfl
      exact tx (s.unique_right ha.rev hb)
    have bc : b ≠ c := by
      rintro rfl
      exact yr (s.unique_right hc hb.rev)
    have ac : a ≠ c := by
      rintro rfl
      exact (ha.either hc).elim tx.symm rx.symm
    have hs : ({a,b,c} : Finset α) ⊆ (verts H).filter (fun v => deg H v = 2) := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨deg_filter ha.da (by decide), deg_filter hb.da (by decide), deg_filter hc.da (by decide)⟩
    apply le_trans _ (Finset.card_le_card hs)
    simp [Finset.card_insert_of_notMem,ab,ac,bc]

theorem Frame.no_square (s : Frame H) : ¬ Square H := by
  intro sq
  obtain ⟨_,_,_,_,_,_,h⟩ := s.hex sq
  exact h.impossible s

end PA757.Cycles
