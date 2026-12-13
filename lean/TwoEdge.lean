module

public import FreshEdge

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
The two-edge construction under cut-free and marked hypotheses.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H : System α} {z p q y w : α}
    {b : α → ℕ} {M L : ℕ}

/-- The low-degree obstruction to prescribing z and meeting p,q together. -/
structure Fork (H : System α) (z p q : α) : Prop where
  hz : z ∈ verts H
  hp : p ∈ verts H
  hq : q ∈ verts H
  dz : deg H z ≤ 2
  dp : deg H p ≤ 2
  dq : deg H q ≤ 2
  zp : z ≠ p
  zq : z ≠ q
  pq : p ≠ q
  nonadj : ¬ (adjGraph H).Adj p q
  ip : Incomp H z p
  iq : Incomp H z q

def twoEdge (H : System α) (z p q y w : α) : System α :=
  insert {y,z,w} (insert {p,q,y} H)

/-- All the output properties, including the optional change of anchors.
The fresh leaf is w and the common new point is y. -/
structure TwoEdgeResult (H : System α) (z p q y w : α) : Prop where
  allowed : Allowed (twoEdge H z p q y w)
  connected : Connected (twoEdge H z p q y w)
  card : (twoEdge H z p q y w).card = H.card + 2
  vertices : verts (twoEdge H z p q y w) = insert w (insert y (verts H))
  tau_eq : tau (twoEdge H z p q y w) = tau H + 1
  leaf : deg (twoEdge H z p q y w) w = 1
  potential : U (twoEdge H z p q y w) = U H - 3
  free : CutFree H → CutFree (twoEdge H z p q y w)
  marked : ∀ {b}, Sufficient H b → 0 < b z → 0 < b p → 0 < b q →
    ∃ b', Sufficient (twoEdge H z p q y w) b' ∧
      Excess (twoEdge H z p q y w) b' = Excess H b - 4

theorem Fork.grow (hf : Fork H z p q) (ha : Allowed H) (hc : Connected H)
    (hy : y ∉ verts H) (hw : w ∉ insert y (verts H)) :
    TwoEdgeResult H z p q y w := by
  let K : System α := insert {p,q,y} H
  let J : System α := insert {y,z,w} K
  have hvK : verts K = insert y (verts H) := add_leaf_verts hf.hp hf.hq y
  have hyK : y ∈ verts K := hvK.symm ▸ Finset.mem_insert_self _ _
  have hzK : z ∈ verts K := hvK.symm ▸ Finset.mem_insert_of_mem hf.hz
  have hwK : w ∉ verts K := hvK.symm ▸ hw
  have hwH : w ∉ verts H := fun h => hw (Finset.mem_insert_of_mem h)
  have hyz : y ≠ z := fun h => hy (h.symm ▸ hf.hz)
  have hne : z ∉ ({p,q,y} : Finset α) := by simp [hf.zp,hf.zq,hyz.symm]
  have hn : ¬ (adjGraph K).Adj y z := by
    intro h
    obtain ⟨_, e, he, hye, hze⟩ := adj_iff_incident.mp h
    rcases Finset.mem_insert.mp he with rfl|h
    · exact hne hze
    · exact hy (mem_verts_of_mem h hye)
  have degy : deg K y = 1 := deg_fresh_leaf hy (by simp)
  have subz : deg K z ≤ 2 := by
    dsimp [K]
    rw [deg_insert_fresh (fresh_notMem hy (by simp)), ite_eq_right hne, Nat.add_zero]
    exact hf.dz
  have haK : Allowed K := ha.add_fresh hf.hp hf.hq hy hf.pq hf.nonadj hf.dp hf.dq
  have haJ : Allowed J := haK.add_fresh hyK hzK hwK hyz hn (by omega) subz
  have hcK : Connected K := hc.add_fresh hf.hp hy q
  have hcJ : Connected J := hcK.add_fresh hyK hwK z
  have hvJ : verts J = insert w (verts K) := add_leaf_verts hyK hzK w
  have hmJ : J.card = H.card + 2 := by
    dsimp [J,K]
    rw [Finset.card_insert_of_notMem (fresh_notMem hwK (by simp)),
      Finset.card_insert_of_notMem (fresh_notMem hy (by simp))]
  have htJ : tau J = tau H + 1 := by
    apply Nat.le_antisymm _ (tau_insert_two_fresh_ge ha.inA.edges_nonempty hy hwH hf.ip hf.iq)
    obtain ⟨T,hT,_⟩ := exists_tauSet ha.inA.edges_nonempty
    have hh : IsTransversal J (insert y T) := by
      intro e he
      have hit : y ∈ e → (e ∩ insert y T).Nonempty :=
        fun h => ⟨y, Finset.mem_inter.mpr ⟨h,Finset.mem_insert_self _ _⟩⟩
      rcases Finset.mem_insert.mp he with rfl|he
      · exact hit (by simp)
      rcases Finset.mem_insert.mp he with rfl|he
      · exact hit (by simp)
      exact isTransversal_mono (Finset.subset_insert y T) hT.1 e he
    have hlt := (tau_le_card hh).trans (Finset.card_insert_le y T)
    rw [hT.2] at hlt
    exact hlt
  have hnc := hc.ncomp_eq_one ha.inA
  have hncJ := hcJ.ncomp_eq_one haJ.inA
  have hu : U J = U H - 3 := by
    rw [U, U, hncJ, hnc, hmJ, htJ, hvJ, Finset.card_insert_of_notMem hwK,
      hvK, Finset.card_insert_of_notMem hy]
    omega
  refine ⟨haJ, hcJ, hmJ, hvJ.trans (congrArg (insert w) hvK), htJ,
    deg_fresh_leaf hwK (by simp), hu, ?_, ?_⟩
  · intro hfree
    exact (hfree.add_fresh hf.hp hf.hq hy hf.pq).add_fresh hyK hzK hwK hyz
  · intro b hs bz bp bq
    let d := moveMarks b {p,q} y
    let d' := moveMarks d {z} w
    have hP : ({p,q} : Finset α) ⊆ ({p,q,y} : Finset α) := by simp
    have hZ : ({z} : Finset α) ⊆ ({y,z,w} : Finset α) := by simp
    have hsK : Sufficient K d :=
      hs.move hcK hy (by simp) hP ⟨z,hf.hz,by simp [hf.zp,hf.zq],bz⟩
    have hsJ : Sufficient J d' :=
      hsK.move hcJ hwK (by simp) hZ ⟨y,hyK,by simp [hyz],by simp [d,moveMarks]⟩
    have h1 : weight K d + ({p,q} : Finset α).card = weight H b + 1 := by
      apply weight_move hf.hp hf.hq hy
      · exact Finset.insert_subset_iff.mpr ⟨hf.hp, Finset.singleton_subset_iff.mpr hf.hq⟩
      · intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact bp
        · exact bq
    have h2 : weight J d' + ({z} : Finset α).card = weight K d + 1 := by
      apply weight_move hyK hzK hwK
      · simp [hzK]
      · intro x hx
        obtain rfl := Finset.mem_singleton.mp hx
        simpa [d,moveMarks,hf.zp,hf.zq,hyz.symm] using bz
    rw [Finset.card_pair hf.pq] at h1
    rw [Finset.card_singleton] at h2
    refine ⟨d', hsJ, ?_⟩
    change Excess J d' = Excess H b - 4
    rw [Excess_eq, Excess_eq, hu, hncJ, hnc]
    omega

theorem Fork.exists_result [Infinite α] (hf : Fork H z p q) (ha : Allowed H)
    (hc : Connected H) : ∃ y w, TwoEdgeResult H z p q y w := by
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset (verts H)
  obtain ⟨w,hw⟩ := Infinite.exists_notMem_finset (insert y (verts H))
  exact ⟨y,w,hf.grow ha hc hy hw⟩

/-- Negative U version, needing only the outer induction. -/
theorem Earlier.noFork [Infinite α] (he : Earlier α M) (ha : Allowed H) (hc : CutFree H)
    (hu : U H ≤ 2) (hm : H.card + 2 < M) (hf : Fork H z p q) : False := by
  obtain ⟨y,w,hr⟩ := hf.exists_result ha hc.connected
  have hh := he _ hr.allowed (hr.free hc) (by rw [hr.card]; exact hm)
  rw [hr.potential] at hh
  omega

/-- Zero U version, needing the low-excess induction at the output order. -/
theorem Low.noFork [Infinite α] (hl : Low α M L) (ha : Allowed H) (hc : CutFree H)
    (hu : U H ≤ 3) (hm : H.card + 2 < L) (hf : Fork H z p q) : False := by
  obtain ⟨y,w,hr⟩ := hf.exists_result ha hc.connected
  have hh := hl hr.allowed (hr.free hc) (by rw [hr.card]; exact hm)
  exact hh.noLeaf (by rw [hr.potential]; omega) w hr.leaf

/-- The marked leaf consequence of splitting and the low-excess induction. -/
def NoMarkedLeaf (α : Type*) [DecidableEq α] (M L : ℕ) : Prop :=
  ∀ {H : System α} {b : α → ℕ}, Allowed H → Connected H → Sufficient H b →
    H.card ≤ M → H.card < L → Excess H b ≤ 0 → ∀ x, deg H x ≠ 1

theorem NoMarkedLeaf.noFork [Infinite α] (hl : NoMarkedLeaf α M L)
    (ha : Allowed H) (hc : Connected H) (hs : Sufficient H b)
    (hu : Excess H b ≤ 4) (hm : H.card + 2 ≤ M) (hn : H.card + 2 < L)
    (bz : 0 < b z) (bp : 0 < b p) (bq : 0 < b q)
    (hf : Fork H z p q) : False := by
  obtain ⟨y,w,hr⟩ := hf.exists_result ha hc
  obtain ⟨d,hsd,hde⟩ := hr.marked hs bz bp bq
  exact hl hr.allowed hr.connected hsd (by rw [hr.card]; exact hm) (by rw [hr.card]; exact hn)
    (by rw [hde]; omega) w hr.leaf

end PA757
