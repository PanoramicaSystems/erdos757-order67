import FixedCost
/- Connected failures and the two sides of a replacement at 567.
   The stronger alternatives will also be used at 622.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {R L F D B W C : sys} {e X I : link} {i j p q x y : ℝ} {b : ℝ → ℕ} {M N : ℕ}

namespace Change
variable (h : Change R L I i j p q b)
include h

set_option maxHeartbeats 800000 in
theorem fixed_case (l : Light M N) (he : Prior M) (hm : R.card < M) (hn : R.card < N)
    (c : Connected L) (cut : ¬ CutFree L) (hi : 3 ≤ I.card) (hi' : I.card ≤ 4)
    (bill : cost R b ≤ 622) (low : I.card = 3 → cost R b ≤ 567) (eq : X = I \ {i,j}) :
    ∃ F W, Fixed L F (pins (insert q ((insert p I).erase i))) X p q j W := by
  let d := pins (insert q ((insert p I).erase i))
  have hc : X.card + 2 = I.card := eq.symm ▸ h.rest
  have hx : X ⊆ I := by rw [eq]; exact Finset.sdiff_subset
  have xq : q ∉ X := fun v => h.away (hx v) rfl
  have xj : j ∉ X := by rw [eq]; simp
  have pj := h.ne.2.2.symm
  have qj := h.away h.right
  obtain ⟨s,w,u0⟩ := h.shifted
  change Sufficient L d at s
  change weight L d = _ at w
  change cost L d ≤ _ at u0
  have ub : cost L d ≤ 172 := by omega
  have lb : X.card = 1 → cost L d ≤ 72 := by omega
  have hL := h.card
  obtain ⟨F,sp⟩ := he.splits h.allowed s (by omega) (by omega)
  have g := split_pieces he l h.allowed sp (by omega) (fun _ => by omega) (by omega) (by omega)
  have all := h.groups eq
  have u : UsesMarks L d (insert X (singles p q)) := all.mono (Finset.subset_insert {j} (insert X (singles p q)))
  have ne : ∀ e ∈ insert X (singles p q) ∪ (L \ F), e.Nonempty := by
    intro e he
    rcases Finset.mem_union.mp he with he|he
    · simp only [singles,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · exact Finset.card_pos.mp (by omega)
      · simp
      · simp
    exact h.allowed.inA.edges_nonempty e (Finset.mem_sdiff.mp he).1
  have u' : UsesMarks F (remark L F d) (insert X (singles p q) ∪ (L \ F)) := u.add_joins sp
  obtain ⟨W,hw,sh,bad,_⟩ := g.failure u' ne (fun v => h.cannot_meet hx (sp.meet_of_meet_joins v))
  have xW : X ∈ W := by
    by_contra hn
    apply bad
    apply Works.of_meet g.a.inA (u'.mono hw).onVerts
    apply weaken (h.pq_meet sp)
    intro e he
    rcases Finset.mem_union.mp (hw he) with h|h
    · exact Finset.mem_union_left _ ((Finset.mem_insert.mp h).resolve_left (fun eq => hn (eq ▸ he)))
    exact Finset.mem_union_right _ h
  have bq : 0 < d q := pins_pos.mpr (Finset.mem_insert_self _ _)
  have bj : 0 < d j := pins_pos.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
    ⟨h.ne.1.symm,Finset.mem_insert_of_mem h.right⟩))
  obtain ⟨one,jf⟩ := leaf_one sp h.edge (by simp) h.leaf (by simp) qj bq bj
  have qf : q ∈ verts F := sp.verts_eq.symm ▸ mem_verts_of_mem h.edge (by simp)
  have hq : ({q}:link) ∈ insert X (singles p q) ∪ (L \ F) := Finset.mem_union_left _ (Finset.mem_insert_of_mem (by simp [singles]))
  exact ⟨F,insert {q} W,h.allowed.inA,c,cut,sp,g,ub,lb,by change weight L d = _; omega,
    by omega,by omega,xq,xj,pj,qj,all,Finset.insert_subset_iff.mpr ⟨hq,hw⟩,
    Finset.mem_insert_of_mem xW,Finset.mem_insert_self _ _,add_short sh one,add_bad bad,
    same_touch (Finset.mem_insert_self _ _) jf qf⟩

theorem disconnected (l : Light M N) (he : Prior M) (hm : R.card < M) (hn : R.card < N)
    (hi : 3 ≤ I.card) (hi' : I.card ≤ 4) (bill : cost R b ≤ 567) : ¬ Connected L := by
  intro c
  have hL := h.card
  have cut : ¬ CutFree L := by
    intro cf
    have hv : 0 ≤ val L := he L h.allowed cf (by omega)
    have hh := h.cost_bound
    rw [cost_eq,h.weight_eq] at hh
    omega
  obtain ⟨F,W,r⟩ := h.fixed_case l he hm hn c cut hi hi' (by omega) (fun _ => bill) rfl
  have hh := h.shifted.2.2
  have := r.count
  omega

theorem sides (l : Light M N) (he : Prior M) (hm : R.card < M) (hn : R.card < N)
    (hi : 3 ≤ I.card) (hi' : I.card ≤ 4) (bill : cost R b ≤ 567) :
    ∃ D B, Divided R L D B I i j p q b ∧ CutFree D ∧ CutFree B ∧
      HasPair D ∧ HasPair B ∧ 25 ≤ val D ∧ 25 ≤ val B ∧ val D + val B ≤ cost R b - 495 := by
  obtain ⟨D,B,u⟩ := h.parts (h.disconnected l he hm hn hi hi' bill) hi'
  have := h.cost_bound
  obtain ⟨d,c,hd,hb,vd,vb⟩ := u.limits he l hm hn (by omega)
  exact ⟨D,B,u,d,c,hd,hb,vd,vb,u.sum⟩

end Change

theorem ColdSet.replace (hr : ColdSet R b I) (hi : i ∈ I) (hj : j ∈ I)
    (old : ({i,j,p}:link) ∈ R) : ∃ q L, Change R L I i j p q b := by
  obtain ⟨q,hq⟩ := Infinite.exists_notMem_finset (verts R)
  exact ⟨q,_,hr,hi,hj,old,hq,rfl⟩

#print axioms Change.sides
#print axioms Change.fixed_case
end PA757.Review.Psi
