import Primary
/- Accounting for two pairs and one singleton on two components.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

structure Sides (H A B : sys) : Prop where
  a : InA H
  pair : comps H = {A,B}
  ne : A ≠ B

namespace Sides
variable (h : Sides H A B)
include h
theorem rev : Sides H B A := ⟨h.a,h.pair.trans (Finset.pair_comm _ _),h.ne.symm⟩
theorem ha : A ∈ comps H := by rw [h.pair];simp
theorem hb : B ∈ comps H := by rw [h.pair];simp
theorem sub : A ⊆ H := (isClosedIn_of_mem_comps h.ha).1
theorem dis : Disjoint (verts A) (verts B) := disjoint_verts_of_comps h.ha h.hb h.ne
theorem union : A ∪ B = H := by
  have hs := biUnion_comps h.a.edges_nonempty
  rw [h.pair] at hs
  simpa using hs
theorem cover : verts H = verts A ∪ verts B := by rw [← verts_union,h.union]
theorem n : (verts H).card = (verts A).card + (verts B).card := by
  rw [h.cover,Finset.card_union_of_disjoint h.dis]
theorem m : H.card = A.card + B.card := by
  have := sum_card_comps h.a.edges_nonempty
  rw [h.pair,Finset.sum_pair h.ne] at this
  exact this.symm
theorem t : tau H = tau A + tau B := by rw [tau_eq_sum_comps h.a.edges_nonempty,h.pair,Finset.sum_pair h.ne]
theorem j : J H ≤ J A + J B := by simpa only [h.union] using J_union A B
theorem w (b : ℝ → ℕ) : weight A b + weight B b = weight H b := by
  have := sum_weight_comps h.a b
  rwa [h.pair,Finset.sum_pair h.ne] at this
theorem price (b : ℝ → ℕ) : cost A b + cost B b ≤ cost H b := by
  have := sum_cost h.a b
  rwa [h.pair,Finset.sum_pair h.ne] at this
theorem either (hx : x ∈ verts H) : x ∈ verts A ∨ x ∈ verts B :=
  Finset.mem_union.mp (h.cover ▸ hx)
theorem smaller : A.card < H.card := by
  have := (nonempty_of_mem_comps h.hb).card_pos
  have := h.m
  omega
theorem meet {U V : sys} (a : CanMeet A U) (b : CanMeet B V) : CanMeet H (U ∪ V) :=
  two_choices h.a h.ha h.hb h.ne a b
theorem combine (hx : IsTauSet A X) (hy : IsTauSet B Y) : IsTauSet H (X ∪ Y) := by
  have ht := transversal_union hx.1 hy.1
  rw [h.union] at ht
  exact ⟨ht,le_antisymm ((Finset.card_union_le _ _).trans
    (by rw [hx.2,hy.2,h.t])) (tau_le_card ht)⟩
end Sides

theorem two_sides (a : InA H) (s : Sufficient H b) (w : weight H b ≤ 5)
    (nt : ¬ Connected H) (hz : z ∈ verts H) :
    ∃ A B, Sides H A B ∧ z ∈ verts A := by
  have hne : 1 ≤ ncomp H := one_le_ncomp a.edges_nonempty
    (by obtain ⟨e,he,_⟩ := in_verts_iff.mp hz;exact ⟨e,he⟩)
  have hc : ncomp H ≠ 1 := fun hh => nt (connected_of_ncomp a hh)
  have := s.two_le_weight
  have hx : ncomp H = 2 := by omega
  rw [ncomp_eq_card_comps] at hx
  obtain ⟨A,B,ne,eq⟩ := Finset.card_eq_two.mp hx
  have h : Sides H A B := ⟨a,eq,ne⟩
  rcases h.either hz with ha|hb
  · exact ⟨A,B,h,ha⟩
  · exact ⟨B,A,h.rev,hb⟩

theorem uses_exact (u : UsesMarks H b D) (w : weight H b ≤ size D) (hx : x ∈ verts H) :
    deg D x = b x := by
  have := (Finset.sum_le_sum (s:=verts H) u.count)
  apply (Finset.sum_eq_sum_iff_of_le u.count).mp _ x hx
  have hz : ∀ y ∈ verts H, y ∉ verts D → deg D y = 0 := fun y _ hn =>
    Nat.eq_zero_of_not_pos fun h => hn (mem_verts_of_deg_pos h)
  have hs := Finset.sum_subset u.onVerts hz
  rw [sum_deg_card] at hs
  unfold weight size at w
  omega

theorem weight_links (H D : sys) : weight H (deg D) = ∑ e ∈ D, (verts H ∩ e).card := by
  have hx (x : ℝ) : deg D x = ∑ e ∈ D, if x ∈ e then 1 else 0 := by
    simp [deg,Finset.sum_boole]
  unfold weight
  simp_rw [hx]
  rw [Finset.sum_comm]
  simp

theorem uses_weight (u : UsesMarks H b D) (w : weight H b ≤ size D) (hc : C ⊆ H) :
    weight C b = ∑ e ∈ D, (verts C ∩ e).card := by
  rw [← weight_links]
  exact Finset.sum_congr rfl (fun _ hx => (uses_exact u w (verts_mono hc hx)).symm)

noncomputable abbrev FiveList (z : ℝ) (e f : link) : sys := {{z},e,f}

structure FiveReq (H : sys) (b : ℝ → ℕ) (z : ℝ) (e f : link) : Prop where
  a : Allowed H
  s : Sufficient H b
  lm : LowMarks H b
  w : weight H b = 5
  he : e.card = 2
  hf : f.card = 2
  ne : e ≠ f
  used : UsesMarks H b (FiveList z e f)
  free : FreePairs H (FiveList z e f)
  bad : ¬ CanMeet H (FiveList z e f)

namespace FiveReq
variable (r : FiveReq H b z e f)
include r

theorem rev : FiveReq H b z f e := by
  have eq : FiveList z f e = FiveList z e f := by unfold FiveList;rw [Finset.pair_comm f e]
  exact ⟨r.a,r.s,r.lm,r.w,r.hf,r.he,r.ne.symm,eq.symm ▸ r.used,eq.symm ▸ r.free,eq.symm ▸ r.bad⟩

theorem hz : z ∈ verts H := r.used.onVerts (mem_verts_of_mem
  (show ({z}:link) ∈ FiveList z e f by simp [FiveList]) (Finset.mem_singleton_self _))

theorem sub : e ⊆ verts H := (edge_subset_verts
  (show e ∈ FiveList z e f by simp [FiveList])).trans r.used.onVerts

theorem zother : ({z}:link) ∉ ({e,f}:sys) := by
  intro h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  have := r.he
  have := r.hf
  rcases h with rfl|rfl <;> simp_all only [Finset.card_singleton] <;> omega

theorem full : size (FiveList z e f) = 5 := by
  rw [size,FiveList,Finset.sum_insert r.zother,Finset.sum_pair r.ne,r.he,r.hf,Finset.card_singleton]
  decide

theorem active (hx : x ∈ verts H) : 0 < b x ↔ x = z ∨ x ∈ e ∨ x ∈ f := by
  rw [← uses_exact r.used (by rw [r.w,r.full]) hx,deg_mem_iff]
  simp [FiveList,verts_insert,verts_singleton]

theorem pos : 0 < b z := (r.active r.hz).mpr (.inl rfl)
theorem mark (hx : x ∈ e) : 0 < b x := (r.active (r.sub hx)).mpr (.inr (.inl hx))

theorem count (hc : C ⊆ H) :
    weight C b = (verts C ∩ {z}).card + ((verts C ∩ e).card + (verts C ∩ f).card) := by
  rw [uses_weight r.used (by rw [r.w,r.full]) hc,FiveList,Finset.sum_insert r.zother,Finset.sum_pair r.ne]

end FiveReq
#print axioms FiveReq.count
end PA757.Review.Psi
