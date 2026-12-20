import Support

/-! The second lift gives the smaller host. A missing replacement edge
would violate the transversal inequality, so the order drop is exact. -/

namespace Descent
open Liu757 OpenProblemsLab.HY

def Smaller (H : Fam) : Prop :=
  ∃ J : Fam, InQ J ∧ Joined J ∧ 14 < (verts J).card ∧
    (verts J).card + 9 = (verts H).card ∧ J.card + 9 = H.card ∧
    τ J + 4 = τ H ∧ 3 * (verts J).card + J.card = 9 * τ J ∧ Split J

namespace Window
variable {H : Fam} (p : Window H)

theorem reconnect {R : Fam} {g : Fin 9 → ℕ}
    (qr : InQ R) (vr : verts R ⊆ insert p.c (p.remaining g))
    (no : ∀ e ∈ R, p.c ∈ e → p.v ∉ e) (sv : insert p.v (insert p.w p.S) ⊆ p.remaining g) :
    let B := insert ({p.b,p.c,p.v} : Pts) R
    InQ (p.A p.b ∪ B) ∧ B.card = R.card + 1 ∧ Disjoint p.L (verts B) ∧
    verts (p.A p.b ∪ B) ⊆ p.L ∪ insert p.b (insert p.c (p.remaining g)) := by
  let B := insert ({p.b,p.c,p.v} : Pts) R
  have bv : p.b ≠ p.v := fun h => p.bg (h.symm ▸ p.vg)
  have cv : p.c ≠ p.v := fun h => p.cg (h.symm ▸ p.vg)
  have bn : p.b ∉ verts R := by
    intro h
    exact p.bg (p.rem_sub ((Finset.mem_insert.mp (vr h)).resolve_left p.bc))
  have vb : verts B ⊆ insert p.b (insert p.c (p.remaining g)) := by
    apply verts_ins _ (vr.trans (Finset.subset_insert ..))
    have vm := sv (Finset.mem_insert_self ..)
    simp [Finset.insert_subset_iff,vm]
  have lb : Disjoint p.L (verts B) := by
    apply p.fresh.mono_right
    apply vb.trans
    exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _
      (p.rem_sub.trans (Finset.subset_insert ..)))
  have sb : p.S ⊆ insert p.b (insert p.c (p.remaining g)) := by
    intro z hz
    have hm := sv (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
    simp [hm]
  refine ⟨p.frame.valid _ p.bl p.bs B (leafQ qr bn p.bc bv cv no) lb ?_,
    Finset.card_insert_of_notMem (new_edge bn (by simp)),lb,
    p.frame.on_ground p.bl p.bs vb (by simp) sb⟩
  intro e he be
  rcases Finset.mem_insert.mp he with rfl|h
  · simp [p.bs,p.cs,p.vn]
  exact (bn (subset_verts h be)).elim

theorem descend (bound : Bound) (prop4 : PropFour ℕ) (hq : InQ H)
    (gap : (verts H).card = H.card + 2) (tight : 3 * (verts H).card + H.card = 9 * τ H)
    (big : 24 ≤ (verts H).card) (p : Window H) : Smaller H := by
  obtain ⟨hd,t,g,hg,hb,hi,ha⟩ := p.compression bound prop4 hq gap tight
  obtain ⟨vs,nr,gr⟩ := p.survives hq hd hg hb hi ha
  obtain ⟨E,J,hy,hne,he,hj⟩ := p.links hd
  have bare := tight_bare bound prop4 hq tight.le
  obtain ⟨two,loc⟩ := p.helpers hq bare hg hb hi ha vs hy hne he hj
  have sv := p.retained hg hb ha
  have wv : p.w ∈ verts (p.residual g) := by rw [vs]; exact sv (by simp)
  obtain ⟨R,qr,subR,countR,vr,no,pay⟩ := p.replacement hq wv two loc
  let B := insert ({p.b,p.c,p.v} : Pts) R
  let N := p.A p.b ∪ B
  let V := p.L ∪ insert p.b (insert p.c (p.remaining g))
  obtain ⟨qn,cb,lb,sn⟩ := p.reconnect qr vr no sv
  change InQ N at qn
  change B.card = R.card + 1 at cb
  change verts N ⊆ V at sn
  have cn : N.card = p.L.card + B.card := p.frame.add_count p.bl p.bs lb
  have cv : V.card = p.L.card + ((p.remaining g).card + 2) := by
    have h1 : Disjoint p.L (insert p.b (insert p.c (p.remaining g))) :=
      p.fresh.mono_right (Finset.insert_subset_insert _ (Finset.insert_subset_insert _
        (p.rem_sub.trans (Finset.subset_insert ..))))
    have h2 : p.c ∉ p.remaining g := fun h => p.cg (p.rem_sub h)
    have h3 : p.b ∉ p.remaining g := fun h => p.bg (p.rem_sub h)
    unfold V
    rw [Finset.card_union_of_disjoint h1,Finset.card_insert_of_notMem
      (by simp [p.bc,h3]),Finset.card_insert_of_notMem h2]
  have lift : τ H ≤ τ N + 4 := by
    obtain ⟨T,cov,sz⟩ := qn.clean.opt
    rw [← sz]
    refine p.final_cost hg (hb.trans p.lower_sub) hy hi ?_
      (pay T (cov.mono (Finset.Subset.trans (Finset.subset_insert ..)
        (show B ⊆ N from Finset.subset_union_right))))
    exact cov.mono (Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.insert_subset_insert _ subR))
  have ch := p.hcount
  have low := bound qn
  have up := Finset.card_le_card sn
  have gapN : V.card = N.card + 2 := by omega
  have bigN : 14 < V.card := by omega
  have hs : 3 * V.card + N.card ≤ 9 * τ N := by omega
  obtain ⟨ev,join,eq,noleaf⟩ := finish_host bound prop4 qn sn gapN bigN hs
  have hR := Finset.card_le_card subR
  have hv := Finset.card_le_card sv
  rw [Finset.card_insert_of_notMem (by simp [p.vw,p.vn]),
      Finset.card_insert_of_notMem p.wn] at hv
  have := p.frame.size
  refine ⟨N,qn,join,by omega,by omega,by omega,by omega,eq,?_⟩
  exact p.frame.split _ p.bl p.bs B lb (by omega) noleaf

end Window
end Descent
