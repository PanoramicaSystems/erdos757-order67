module

public import LeafFacts

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Two distinct marked points cannot both obstruct one nonadjacent pair
of marked points at excess at most eight. We follow the marks through
the first fork and use the marked leaf lemma on the second fork.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H : System α}
    {p q y z s w : α} {b : α → ℕ} {M L : ℕ}

theorem TwoEdgeResult.second (hr : TwoEdgeResult H z p q y w) (hf : Fork H z p q)
    (hg : Fork H s p q) (hzs : z ≠ s) (hy : y ∉ verts H) (hw : w ∉ insert y (verts H)) :
    Fork (twoEdge H z p q y w) w y s := by
  let K : System α := insert {p,q,y} H
  let J := twoEdge H z p q y w
  have hwH : w ∉ verts H := fun hh => hw (Finset.mem_insert_of_mem hh)
  have hwy : w ≠ y := fun hh => hw (Finset.mem_insert.mpr (Or.inl hh))
  have hws : w ≠ s := fun hh => hwH (hh.symm ▸ hg.hz)
  have hys : y ≠ s := fun hh => hy (hh.symm ▸ hg.hz)
  have hwK : w ∉ verts K := by rw [show verts K = _ from add_leaf_verts hf.hp hf.hq y]; exact hw
  have hsP : s ∉ ({p,q,y} : Finset α) := by simp [hg.zp,hg.zq,hys.symm]
  have hsZ : s ∉ ({y,z,w} : Finset α) := by simp [hys.symm,hzs.symm,hws.symm]
  have dy : deg J y ≤ 2 := by
    change deg (insert {y,z,w} K) y ≤ 2
    rw [deg_insert_fresh (fresh_notMem hwK (by simp))]
    have hdy : deg K y = 1 := deg_fresh_leaf hy (by simp)
    rw [hdy]; simp
  have ds : deg J s ≤ 2 := by
    change deg (insert {y,z,w} K) s ≤ 2
    rw [deg_insert_fresh (fresh_notMem hwK (by simp)), ite_eq_right hsZ, Nat.add_zero]
    unfold K
    rw [deg_insert_fresh (fresh_notMem hy (by simp)), ite_eq_right hsP, Nat.add_zero]
    exact hg.dz
  have hn : ¬ (adjGraph J).Adj y s := by
    intro h
    obtain ⟨_,e,he,hye,hse⟩ := adj_iff_incident.mp h
    rcases Finset.mem_insert.mp he with rfl|he
    · exact hsZ hse
    rcases Finset.mem_insert.mp he with rfl|he
    · exact hsP hse
    exact hy (mem_verts_of_mem he hye)
  have iwy : Incomp J w y :=
    leaf_incomp hr.leaf (Finset.mem_insert_self _ _) (by simp) (by simp) hwy
  refine ⟨by rw [hr.vertices]; simp,by rw [hr.vertices]; simp,
    by rw [hr.vertices]; simp [hg.hz],by rw [hr.leaf]; omega,
    dy,ds,hwy,hws,hys,hn,iwy,?_⟩
  intro T ht hwst
  obtain ⟨hwt,hst⟩ := hwst
  have hyT : y ∉ T := fun h => iwy T ht ⟨hwt,h⟩
  have hsT := Finset.mem_erase.mpr ⟨hws.symm,hst⟩
  have hto : IsTauSet H (T.erase w) := by
    constructor
    · intro e he
      obtain ⟨a,ha⟩ := ht.1 e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he))
      obtain ⟨hae,hat⟩ := Finset.mem_inter.mp ha
      exact ⟨a,Finset.mem_inter.mpr ⟨hae,Finset.mem_erase.mpr
        ⟨fun h => hwH (mem_verts_of_mem he (h ▸ hae)),hat⟩⟩⟩
    · rw [Finset.card_erase_of_mem hwt,ht.2,hr.tau_eq]
      omega
  obtain ⟨a,ha⟩ := ht.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨hae,hat⟩ := Finset.mem_inter.mp ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at hae
  have hpw : p ≠ w := fun h => hwH (h ▸ hf.hp)
  have hqw : q ≠ w := fun h => hwH (h ▸ hf.hq)
  rcases hae with rfl|rfl|rfl
  · exact hg.ip _ hto ⟨hsT, Finset.mem_erase.mpr ⟨hpw,hat⟩⟩
  · exact hg.iq _ hto ⟨hsT, Finset.mem_erase.mpr ⟨hqw,hat⟩⟩
  · exact hyT hat

theorem TwoEdgeResult.markFourth (hr : TwoEdgeResult H z p q y w) (hf : Fork H z p q)
    (hg : Fork H s p q) (hzs : z ≠ s) (hy : y ∉ verts H) (hw : w ∉ insert y (verts H))
    (ha : Allowed H) (hc : Connected H) (hb : Sufficient H b)
    (bz : 0 < b z) (bp : 0 < b p) (bq : 0 < b q) (bs : 0 < b s) :
    ∃ d, Sufficient (twoEdge H z p q y w) d ∧
      Excess (twoEdge H z p q y w) d = Excess H b - 4 ∧ 0 < d w ∧ 0 < d y ∧ 0 < d s := by
  let K : System α := insert {p,q,y} H
  let J := twoEdge H z p q y w
  have hvK : verts K = insert y (verts H) := add_leaf_verts hf.hp hf.hq y
  have hyK : y ∈ verts K := hvK.symm ▸ Finset.mem_insert_self _ _
  have hzK : z ∈ verts K := hvK.symm ▸ Finset.mem_insert_of_mem hf.hz
  have hwK : w ∉ verts K := hvK.symm ▸ hw
  have hyz : y ≠ z := fun hh => hy (hh.symm ▸ hf.hz)
  have hyw : y ≠ w := fun hh => hwK (hh ▸ hyK)
  have hsy : s ≠ y := fun hh => hy (hh ▸ hg.hz)
  have hsw : s ≠ w := fun hh => hw (Finset.mem_insert_of_mem (hh ▸ hg.hz))
  have hcK : Connected K := hc.add_fresh hf.hp hy q
  let d := moveMarks b {p,q} y
  let d' := moveMarks d {z} w
  have hP : ({p,q} : Finset α) ⊆ ({p,q,y} : Finset α) := by simp
  have hZ : ({z} : Finset α) ⊆ ({y,z,w} : Finset α) := by simp
  have hsK : Sufficient K d :=
    hb.move hcK hy (by simp) hP ⟨z,hf.hz,by simp [hf.zp,hf.zq],bz⟩
  have hsJ : Sufficient J d' :=
    hsK.move hr.connected hwK (by simp) hZ ⟨y,hyK,by simp [hyz],by simp [d,moveMarks]⟩
  have h1 : weight K d + ({p,q} : Finset α).card = weight H b + 1 := by
    apply weight_move hf.hp hf.hq hy
    · exact Finset.insert_subset_iff.mpr ⟨hf.hp, Finset.singleton_subset_iff.mpr hf.hq⟩
    · intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact bp
      · exact bq
  have h2 : weight J d' + ({z} : Finset α).card = weight K d + 1 := by
    apply weight_move hyK hzK hwK
    · simp [hzK]
    · intro a ha
      obtain rfl := Finset.mem_singleton.mp ha
      simpa [d,moveMarks,hf.zp,hf.zq,hyz.symm] using bz
  rw [Finset.card_pair hf.pq] at h1
  rw [Finset.card_singleton] at h2
  refine ⟨d',hsJ,?_,by simp [d',moveMarks],by simp [d',d,moveMarks,hyw,hyz],?_⟩
  · rw [Excess_eq,Excess_eq,hr.potential,hr.connected.ncomp_eq_one hr.allowed.inA,
      hc.ncomp_eq_one ha.inA]
    unfold J at h2
    omega
  · simpa [d',d,moveMarks,hsw,hsy,hzs.symm,hg.zp,hg.zq] using bs

theorem NoMarkedLeaf.noDoubleFork [Infinite α] (hl : NoMarkedLeaf α M L)
    (ha : Allowed H) (hc : Connected H) (hb : Sufficient H b)
    (hu : Excess H b ≤ 8) (hm : H.card + 4 ≤ M) (hn : H.card + 4 < L)
    (bz : 0 < b z) (bp : 0 < b p) (bq : 0 < b q) (bs : 0 < b s)
    (hf : Fork H z p q) (hg : Fork H s p q) (hzs : z ≠ s) : False := by
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset (verts H)
  obtain ⟨w,hw⟩ := Infinite.exists_notMem_finset (insert y (verts H))
  have hr := hf.grow ha hc hy hw
  have hf' := hr.second hf hg hzs hy hw
  obtain ⟨d,hsd,hed,bw,by',bs'⟩ :=
    hr.markFourth hf hg hzs hy hw ha hc hb bz bp bq bs
  exact hl.noFork hr.allowed hr.connected hsd (by omega)
    (by rw [hr.card]; omega) (by rw [hr.card]; omega) bw by' bs' hf'

end PA757
