import ThreeCubic
/- A piece may be reserved completely through cost 69 when it has an old mark.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G W : sys} {T X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

theorem avoid_hall (a : InA H) (sp : Splits H m F) (pc : Pieces F (remark H F m))
    (bill : cost H m ≤ 69) (hc : C ∈ comps F) (hz : z ∈ verts C) (mz : 0 < m z)
    (hx : x ∈ verts H) (mx : 0 < m x) (out : x ∉ verts C)
    (hw : W ⊆ ({{x}} : sys) ∪ (H \ F)) :
    W.card ≤ ∑ A ∈ W.biUnion (fun e => (meetingPieces F e).erase C), capacity (remark H F m) A := by
  let v := capacity (remark H F m)
  let R := W.biUnion (fun e => (meetingPieces F e).erase C)
  change W.card ≤ ∑ A ∈ R, v A
  by_contra! low
  have nz : C ∉ R := by
    intro h
    obtain ⟨e,_,hc⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_erase.mp hc).1 rfl
  have rn : R.Nonempty := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
    have ex : ∃ y ∈ e, y ∈ verts F ∧ y ∉ verts C := by
      rw [sp.verts_eq]
      rcases Finset.mem_union.mp (hw he) with h|h
      · rw [Finset.mem_singleton.mp h]
        exact ⟨x,by simp,hx,out⟩
      obtain ⟨y,hy,hc⟩ := Finset.not_subset.mp (sp.crosses e h C hc)
      exact ⟨y,hy,mem_verts_of_mem (Finset.mem_sdiff.mp h).1 hy,hc⟩
    obtain ⟨y,hy,yf,yc⟩ := ex
    have ny : compOf F y ≠ C := fun eq => yc (eq ▸ mem_verts_compOf yf)
    exact ⟨_,Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_erase.mpr
      ⟨ny,meeting_of_mem (mem_comps.mpr ⟨y,yf,rfl⟩) hy (mem_verts_compOf yf)⟩⟩⟩
  have rl : R.card ≤ ∑ A ∈ R, v A := by
    simpa using (Finset.sum_le_sum (s:=R) (f:=fun _ => (1:ℕ)) (g:=v)
      (fun A _ => (cap_range _ A).1))
  have ne : ({z}:link) ∉ W := by
    intro h
    rcases Finset.mem_union.mp (hw h) with k|k
    · have eq : z = x := by simpa using k
      exact out (eq ▸ hz)
    have := a.1.card3 _ (Finset.mem_sdiff.mp k).1
    simp at this
  have sub : insert {z} W ⊆ singles z x ∪ (H \ F) := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · simp [singles]
    rcases Finset.mem_union.mp (hw he) with h|h
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
    exact Finset.mem_union_right _ h
  have inH := verts_mono ((isClosedIn_of_mem_comps hc).1.trans sp.sub) hz
  have paid : size (insert {z} W) ≤ marks F (insert {z} W) (remark H F m) := (((single_pair_marks inH hx mz mx).add_joins sp).mono sub).size_le
  have touch : touched F (insert {z} W) = insert C R := by
    ext A
    rw [touch_iff,Finset.mem_insert]
    constructor
    · rintro ⟨e,he,ha⟩
      rcases Finset.mem_insert.mp he with rfl|he
      · rw [met_eq_of_sub hc (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr hz)] at ha
        exact .inl (Finset.mem_singleton.mp ha)
      by_cases eq : A = C
      · exact .inl eq
      exact .inr (Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_erase.mpr ⟨eq,ha⟩⟩)
    rintro (rfl|h)
    · exact ⟨{z},Finset.mem_insert_self _ _,meeting_of_mem hc (by simp) hz⟩
    obtain ⟨e,he,ha⟩ := Finset.mem_biUnion.mp h
    exact ⟨e,Finset.mem_insert_of_mem he,(Finset.mem_erase.mp ha).2⟩
  have price := (pc.total_cost (insert {z} W)).trans ((cost_split a sp).trans bill)
  rw [touch,Finset.card_insert_of_notMem nz,Finset.sum_insert nz] at price
  obtain ⟨sz,n⟩ := singles_shape a sub
  rw [Finset.card_insert_of_notMem ne] at sz n
  have := rn.card_pos
  have := cap_range (remark H F m) C
  change 45*((marks F (insert {z} W) (remark H F m) : ℤ) - 2*((R.card+1:ℕ) : ℤ)) +
    25*(2*((R.card+1:ℕ) : ℤ) - ((capacity (remark H F m) C + ∑ A ∈ R, v A : ℕ) : ℤ)) ≤ 69 at price
  omega

#print axioms avoid_hall
end PA757.Review.Psi
