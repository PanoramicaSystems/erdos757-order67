import ArcLink
/- Exact vector and value of the two-edge addition. Four old positions suffice.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys} {x y z w u v a b c d p q r t : ℝ} {e f g T : link}
namespace Gap
variable (j : Gap H x y z)
include j

theorem ports (hw : w ∉ verts (room H x y z)) :
    Ports (room H x y z) (j.joined w) j.L.anchors := by
  refine ⟨(Finset.subset_insert _ _).trans (Finset.subset_insert _ _),?_⟩
  intro e he no t ht old
  have tw : t ≠ w := fun eq => hw (eq ▸ old)
  simp only [joined,Finset.mem_insert,no,or_false] at he
  rcases he with rfl|rfl <;> simp only [Wing.anchors,Wing.P,Wing.Q,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,tw] at ht ⊢ <;> tauto

theorem join_counts (hw : w ∉ verts (room H x y z)) :
    (verts (j.joined w)).card = (verts (room H x y z)).card + 1 ∧
      (j.joined w).card = (room H x y z).card + 2 ∧
      tau (j.joined w) = tau (room H x y z) + 1 := by
  have hw' : w ∈ verts (j.joined w) := mem_verts_of_mem (Finset.mem_insert_self _ _) (by simp)
  have s := Finset.insert_subset_iff.mpr ⟨hw',verts_mono (j.ports hw).1⟩
  have n := Finset.card_le_card s
  rw [Finset.card_insert_of_notMem hw] at n
  refine ⟨le_antisymm (j.joinedN w) n,?_,le_antisymm ?_ (j.joinedTau hw)⟩
  · have dif : ({j.L.p,j.L.h,w}:link) ≠ {j.L.u,j.L.v,w} := by
      intro eq
      have mem : j.L.h ∈ ({j.L.u,j.L.v,w}:link) := by rw [← eq];simp
      have hd : j.L.h ≠ w := fun eq => hw (eq ▸ j.old4.2.2.2)
      simp [Ne.symm (unequal_deg j.L.du j.L.outside.db),
        Ne.symm (unequal_deg j.L.dv j.L.outside.db),hd] at mem
    have up : ({j.L.u,j.L.v,w}:link) ∉ room H x y z := fresh_notMem hw (by simp)
    have pk : ({j.L.p,j.L.h,w}:link) ∉ room H x y z := fresh_notMem hw (by simp)
    rw [joined,Finset.card_insert_of_notMem (by simp [dif,pk]),Finset.card_insert_of_notMem up]
  obtain ⟨T,ht,_⟩ := exists_tauSet j.allowed.inA.edges_nonempty
  have cover : IsTransversal (j.joined w) (insert w T) := by
    intro e he
    simp only [joined,Finset.mem_insert] at he
    rcases he with rfl|rfl|he
    · exact ⟨w,Finset.mem_inter.mpr ⟨by simp,by simp⟩⟩
    · exact ⟨w,Finset.mem_inter.mpr ⟨by simp,by simp⟩⟩
    exact isTransversal_mono (Finset.subset_insert _ _) ht.1 _ he
  exact (tau_le_card cover).trans ((Finset.card_insert_le _ _).trans (by rw [ht.2]))

theorem undo :
    del H {z} = insert {x,j.L.a,j.L.h} (insert {y,j.L.a,j.R.a}
      (insert {x,y,j.L.p} (insert {x,j.L.u,j.L.v} (room H x y z)))) := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    by_cases inR : e ∈ room H x y z
    · simp [inR]
    simp only [Finset.mem_insert]
    rcases j.lost he inR with k|k|k|k <;> tauto
  have count (e f g h : link) (R : sys) :
      (insert e (insert f (insert g (insert h R)))).card ≤ R.card + 4 := by
    have := Finset.card_insert_le e (insert f (insert g (insert h R)))
    have := Finset.card_insert_le f (insert g (insert h R))
    have := Finset.card_insert_le g (insert h R)
    have := Finset.card_insert_le h R
    omega
  rw [← j.m_eq]
  exact count _ _ _ _ _

theorem adjacent : (adjGraph (room H x y z)).Adj j.L.p j.L.h := by
  by_contra hn
  obtain ⟨w,hw⟩ := Infinite.exists_notMem_finset (verts (room H x y z))
  have ha := j.joinedA hw hn
  have hc := j.cutFree hw
  have hw' : w ∈ verts (j.joined w) :=
    mem_verts_of_mem (Finset.mem_insert_self _ _) (by simp)
  have hA := Allowed.of_connected ha (j.joinedSub hw) ⟨w,hw',Nat.lt_succ_of_le (j.degW hw)⟩ hc.connected
  obtain ⟨n,m,t⟩ := j.join_counts hw
  have := j.n_eq
  have := j.m_small
  have := j.tau_eq
  have := j.dropZ.tau_eq
  refine j.s.root.down (T:=j.joined w) ⟨hA,hc,by omega,by omega,by omega,?_⟩
    (fun ve s test => test.exclude _ (j.dropZ.at21 ve)
      (.arc hw (by have := ve.edges;omega) s j.undo))
  have p := (j.ports hw).loss
  rw [j.L.count j.s] at p
  have v := j.bound
  rw [val_eq (room H x y z)] at v
  rw [val_eq]
  omega

end Gap

#print axioms Gap.adjacent
end PA757.Review.Psi.Rings

