import Window
import Extend

/-!
A leaf in a system with two more vertices than edges can be removed
without losing any other vertex, unless the system consists of just
one edge. We use this fact repeatedly to find the first high vertex.
-/
namespace Descent

open Liu757 OpenProblemsLab.HY

namespace Extraction

variable {R F P G H : Fam} {b c d v w y z x : ℕ} {e : Pts}
  {A : ℕ → Fam} {L S : Pts}

private lemma pos : 0 < deg R x ↔ x ∈ verts R := by
  simp [deg, Finset.card_pos, Finset.Nonempty, mem_verts]

private lemma leaf_vertex (hx : deg R x = 1) : x ∈ verts R :=
  pos.mp (by rw [hx]; decide)

private lemma mono (hs : F ⊆ R) (x : ℕ) : deg F x ≤ deg R x :=
  Finset.card_le_card (Finset.filter_subset_filter _ hs)

/-- Removing the unique edge of b, with a chosen order of its two children. -/
private structure Peel (R F : Fam) (b c v : ℕ) : Prop where
  shape : R = insert {b,c,v} F
  verts_eq : verts R = insert b (verts F)
  gone : b ∉ verts F
  gap : (verts F).card = F.card + 2
  bc : b ≠ c
  bv : b ≠ v
  cv : c ≠ v

private lemma peel (hq : InQ R) (gap : (verts R).card = R.card + 2)
    (big : 1 < R.card) (hb : deg R b = 1)
    (he : e ∈ R) (hbe : b ∈ e) (hce : c ∈ e) (hcb : c ≠ b) :
    ∃ v F, e = {b,c,v} ∧ Peel R F b c v := by
  have hce' := Finset.mem_erase.mpr ⟨hcb,hce⟩
  have hsize := hq.l3.card3 e he
  have hc := Finset.card_erase_add_one hbe
  have hv := Finset.card_erase_add_one hce'
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp
    (show ((e.erase b).erase c).card = 1 by omega)
  have hve : v ∈ (e.erase b).erase c := hv.symm ▸ Finset.mem_singleton_self v
  obtain ⟨hvc,hve⟩ := Finset.mem_erase.mp hve
  have hvb := (Finset.mem_erase.mp hve).1
  have heq : e = {b,c,v} := by
    rw [← hv, Finset.insert_erase hce', Finset.insert_erase hbe]
  let F := R.erase e
  have hf : F ⊆ R := Finset.erase_subset ..
  have hm : F.card + 1 = R.card := Finset.card_erase_add_one he
  have hgone : b ∉ verts F := by
    intro h
    obtain ⟨f,hf,hbf⟩ := mem_verts.mp h
    obtain ⟨hfe,hf⟩ := Finset.mem_erase.mp hf
    exact hfe (Finset.card_le_one_iff.mp hb.le (Finset.mem_filter.mpr ⟨hf,hbf⟩)
      (Finset.mem_filter.mpr ⟨he,hbe⟩))
  have hsub : insert b (verts F) ⊆ verts R :=
    Finset.insert_subset (subset_verts he hbe) (verts_mono hf)
  have hcount := Finset.card_le_card hsub
  have hgap := hq.gap F hf (Finset.card_pos.mp (by omega))
  have hcard := Finset.card_insert_of_notMem hgone
  refine ⟨v,F,heq,?_,(Finset.eq_of_subset_of_card_le hsub (by omega)).symm,hgone,
    by omega,hcb.symm,hvb.symm,hvc.symm⟩
  rw [← heq]
  exact (Finset.insert_erase he).symm

namespace Peel

private lemma sub (h : Peel R F b c v) : F ⊆ R := by
  rw [h.shape]
  exact Finset.subset_insert ..

private lemma edge (h : Peel R F b c v) : {b,c,v} ∈ R := by
  rw [h.shape]
  exact Finset.mem_insert_self ..

private lemma off (h : Peel R F b c v) : {b,c,v} ∉ F :=
  fun hh => h.gone (subset_verts hh (by simp))

private lemma lt (h : Peel R F b c v) : F.card < R.card := by
  rw [h.shape, Finset.card_insert_of_notMem h.off]
  omega

private lemma child (h : Peel R F b c v) (hx : x ∈ ({b,c,v} : Pts)) (hxb : x ≠ b) :
    x ∈ verts F := by
  have hm := subset_verts h.edge hx
  rw [h.verts_eq] at hm
  exact (Finset.mem_insert.mp hm).resolve_left hxb

private lemma debit (h : Peel R F b c v) (hx : x ∈ ({b,c,v} : Pts)) :
    deg R x = deg F x + 1 := by
  unfold deg
  rw [h.shape, Finset.filter_insert, ite_eq_left hx, Finset.card_insert_of_notMem]
  exact fun hh => h.off (Finset.mem_filter.mp hh).1

private lemma keep (h : Peel R F b c v) (hx : x ∉ ({b,c,v} : Pts)) :
    deg R x = deg F x := by
  unfold deg
  rw [h.shape, Finset.filter_insert, ite_eq_right hx]

private lemma cost (h : Peel R F b c v) (hx : x ∈ ({b,c,v} : Pts)) (hxb : x ≠ b) :
    2 ≤ deg R x := by
  have := pos.mpr (h.child hx hxb)
  rw [h.debit hx]
  omega

/-- No other leaf can lie on this edge. -/
private lemma save (h : Peel R F b c v) (hx : deg R x = 1) (hxb : x ≠ b) :
    x ∉ ({b,c,v} : Pts) ∧ deg F x = 1 := by
  have hn : x ∉ ({b,c,v} : Pts) := by
    intro hm
    have := h.cost hm hxb
    omega
  exact ⟨hn,(h.keep hn).symm.trans hx⟩

end Peel

/-- At every recursive call there are at least two reserved leaves
in addition to the current one, and more than one edge. -/
private structure Row (R : Fam) (b : ℕ) (S : Pts) : Prop where
  gap : (verts R).card = R.card + 2
  free : b ∉ S
  size : 2 ≤ S.card
  leaves : ∀ x ∈ insert b S, deg R x = 1
  big : 1 < R.card

namespace Row

private lemma root (h : Row R b S) : deg R b = 1 := h.leaves _ (by simp)

private lemma away (h : Row R b S) (p : Peel R F b c v) (hx : x ∈ S) :
    x ∉ ({b,c,v} : Pts) ∧ deg F x = 1 :=
  p.save (h.leaves x (Finset.mem_insert_of_mem hx)) (fun he => h.free (he ▸ hx))

private lemma right (h : Row R b S) (p : Peel R F b c v) : v ∉ S :=
  fun hv => (h.away p hv).1 (by simp)

private lemma next (h : Row R b S) (p : Peel R F b c v)
    (hc : deg R c = 2) (hv : deg R v = 2) : Row F c (insert v S) := by
  have hvs := h.right p
  have hcs : c ∉ insert v S := by
    intro hmem
    exact (h.away p ((Finset.mem_insert.mp hmem).resolve_left p.cv)).1 (by simp)
  have hl : ∀ x ∈ insert c (insert v S), deg F x = 1 := by
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hs
    · rw [p.debit (by simp)] at hc
      omega
    · rw [p.debit (by simp)] at hv
      omega
    exact (h.away p hs).2
  have hn : 3 ≤ (insert v S).card := by
    rw [Finset.card_insert_of_notMem hvs]
    exact Nat.succ_le_succ h.size
  refine ⟨p.gap,hcs,le_trans (by decide) hn,hl,?_⟩
  have hs : insert c (insert v S) ⊆ verts F := fun x hx => leaf_vertex (hl x hx)
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hcs,p.gap] at hc
  omega

private lemma cut (h : Row R b S) (hq : InQ R)
    (he : e ∈ R) (hbe : b ∈ e) (hce : c ∈ e) (hcb : c ≠ b) :
    ∃ v F, e = {b,c,v} ∧ Peel R F b c v :=
  peel hq h.gap h.big h.root he hbe hce hcb

end Row

/-- Choose either continuation from b. Both children have degree two. -/
private lemma first (hs : Start R b S) (hq : InQ R) (bs : b ∉ S) (size : 2 ≤ S.card) :
    ∃ c v F, Peel R F b c v ∧ Row F c (insert v S) ∧ v ∉ S := by
  have hb := hs.2.1 b (by simp)
  obtain ⟨e,he,hbe⟩ := mem_verts.mp (leaf_vertex hb)
  have hec := hq.l3.card3 _ he
  have hc := Finset.card_erase_add_one hbe
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < (e.erase b).card by omega)
  obtain ⟨hcb,hce⟩ := Finset.mem_erase.mp hc
  have dc := (hs.2.2 e he hbe c hce hcb).1
  have big : 1 < R.card := by
    have hc : deg R c ≤ R.card := Finset.card_filter_le ..
    omega
  have row : Row R b S := ⟨hs.1,bs,size,hs.2.1,big⟩
  obtain ⟨v,F,_,p⟩ := row.cut hq he hbe hce hcb
  have dv := (hs.2.2 _ p.edge (by simp) v (by simp) p.bv.symm).1
  exact ⟨c,v,F,p,row.next p dc dv,row.right p⟩

/-- All children of c in F still have their original degree two.
Linearity rules out their belonging to the previously removed edge. -/
private lemma layer (hq : InQ R) (hs : Start R b S) (p : Peel R F b c v)
    (he : e ∈ F) (hce : c ∈ e) (hde : d ∈ e) (hdc : d ≠ c) : deg F d = 2 := by
  have hne : e ≠ {b,c,v} := fun h => p.off (h ▸ he)
  have hd := (hs.2.2 _ p.edge (by simp) c (by simp) p.bc.symm).2
    e (p.sub he) hce hne d hde hdc
  have hn : d ∉ ({b,c,v} : Pts) := by
    intro hm
    have h₁ := hq.l3.linear _ (p.sub he) _ p.edge hne
    exact hdc (Finset.card_le_one_iff.mp h₁ (Finset.mem_inter.mpr ⟨hde,hm⟩)
      (Finset.mem_inter.mpr ⟨hce,by simp⟩))
  exact (p.keep hn).symm.trans hd

/-- Every edge left at v avoids a vertex of G with residual degree at
least two. Such a vertex had degree at least three before d was peeled. -/
private lemma live (hs : Start R b S) (p : Peel R F b c v) (q : Peel F P c d w)
    (r : Peel P G d y z) (hv : deg G v = 1) (hy : 2 ≤ deg G y) :
    deg (del G {y}) v = 1 := by
  have hdebit := r.debit (x := y) (by simp)
  have hsub := r.sub.trans (q.sub.trans p.sub)
  have hbig : 3 ≤ deg R y :=
    le_trans (show 3 ≤ deg P y by omega) (mono (q.sub.trans p.sub) y)
  have hneq : y ≠ v := by
    intro h
    subst y
    omega
  obtain ⟨e,he,hve⟩ := mem_verts.mp (leaf_vertex hv)
  have hne : e ≠ {b,c,v} := fun h => p.off (h ▸ q.sub (r.sub he))
  have hye : y ∉ e := by
    intro hm
    have h := (hs.2.2 _ p.edge (by simp) v (by simp) p.bv.symm).2
      e (hsub he) hve hne y hm hneq
    omega
  have hmem : e ∈ del G {y} := mem_del.mpr ⟨he,by simpa⟩
  exact Nat.le_antisymm ((mono (del_subset G {y}) v).trans hv.le)
    (pos.mpr (subset_verts hmem hve))

/-- Assemble the path once a high grandchild of c has been found. -/
private lemma assemble (hf : Frame A L S) (eq : H = A b ∪ R) (hl : Disjoint L (verts R))
    (hs : Start R b S) (p : Peel R F b c v) (q : Peel F P c d w)
    (r : Peel P G d y z) (f : Row F c (insert v S)) (t : Row P d (insert w (insert v S)))
    (vs : v ∉ S) (hy : 2 ≤ deg G y) : Nonempty (Window H) := by
  have hws := f.right q
  have hgone : Disjoint ({b,c,d} : Pts) (verts G) := by
    simp only [Finset.disjoint_insert_left,Finset.disjoint_singleton_left]
    exact ⟨fun h => p.gone (verts_mono q.sub (verts_mono r.sub h)),
      fun h => q.gone (verts_mono r.sub h),r.gone⟩
  have hside : Disjoint S {v,w} := by
    simp only [Finset.disjoint_insert_right,Finset.disjoint_singleton_right]
    exact ⟨vs,fun hw => hws (Finset.mem_insert_of_mem hw)⟩
  have leaves : ∀ x ∈ insert v (insert w S), deg G x = 1 := by
    intro x hx
    rw [Finset.insert_comm] at hx
    exact (t.away r hx).2
  have hv := leaves v (by simp)
  have hw := leaves w (by simp)
  have hz := r.child (x := z) (by simp) r.bv.symm
  refine ⟨⟨A,L,S,b,c,d,v,w,y,z,G,hf,?_,r.gap,?_,?_,hgone,?_,hside,leaves,
    live hs p q r hv hy,hy,hz⟩⟩
  · rw [eq,p.shape,q.shape,r.shape]
  · have hb := p.gone
    have hc := q.gone
    rw [q.verts_eq,r.verts_eq] at hb
    rw [r.verts_eq] at hc
    have hv₁ := (t.away r (x := v) (by simp)).1
    have hw₁ := (t.away r (x := w) (by simp)).1
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hb hc hv₁ hw₁ hws
    have hv₂ := leaf_vertex hv
    have hw₂ := leaf_vertex hw
    have hy₂ := r.child (x := y) (by simp) r.bc.symm
    have hne {a u : ℕ} (ha : a ∉ verts G) (hu : u ∈ verts G) : a ≠ u :=
      fun he => ha (he.symm ▸ hu)
    simp [List.nodup_cons]
    exact ⟨⟨p.bc,hb.2.1,p.bv,hne hb.2.2 hw₂,hne hb.2.2 hy₂,hne hb.2.2 hz⟩,
      ⟨q.bc,p.cv,q.bv,hne hc.2 hy₂,hne hc.2 hz⟩,⟨Ne.symm hv₁.1,q.cv,r.bc,r.bv⟩,
      ⟨Ne.symm hws.1,hv₁.2⟩,hw₁.2,r.cv⟩
  · rwa [p.verts_eq,q.verts_eq,r.verts_eq] at hl
  · exact fun x hx => leaf_vertex
      (leaves x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))

/-- If the next Start condition were to fail at a child y of d, choose
the orderings of the two edges to put d and y first. The gap condition
ensures that y survives, so its previous degree could only fail by being
too large. -/
private lemma advance (hq : InQ R) (hf : Frame A L S) (eq : H = A b ∪ R)
    (hl : Disjoint L (verts R)) (hs : Start R b S) (p : Peel R F b c v)
    (f : Row F c (insert v S)) (vs : v ∉ S) (hn : ¬Nonempty (Window H)) :
    Start F c (insert v S) := by
  refine ⟨f.gap,f.leaves,?_⟩
  intro e he hce d hde hdc
  have hd := layer hq hs p he hce hde hdc
  refine ⟨hd,?_⟩
  intro g hg hdg hge y hyg hyd
  have hqF := hq.mono p.sub
  have hy : y ∉ e := by
    intro hm
    have h₁ := hqF.l3.linear _ hg _ he hge
    exact hyd (Finset.card_le_one_iff.mp h₁ (Finset.mem_inter.mpr ⟨hyg,hm⟩)
      (Finset.mem_inter.mpr ⟨hdg,hde⟩))
  obtain ⟨w,P,rfl,q⟩ := f.cut hqF he hce hde hdc
  have hw := layer hq hs p he hce (show w ∈ ({c,d,w} : Pts) by simp) q.bv.symm
  have t := f.next q hd hw
  have hgP : g ∈ P := (Finset.mem_insert.mp (q.shape ▸ hg)).resolve_left hge
  obtain ⟨z,G,_,r⟩ := t.cut (hqF.mono q.sub) hgP hdg hyg hyd
  rw [q.keep hy,r.debit (by simp)]
  have hyG := pos.mpr (r.child (x := y) (by simp) r.bc.symm)
  by_contra h
  exact hn (assemble hf eq hl hs p q r f t vs (by omega))

end Extraction

open Extraction in
/-- Follow degree-two children until the first high child. In the absence
of such a window, extending the frame yields the same hypotheses with one
fewer edge left, which is impossible. -/
theorem extract_window {H R : Fam} {A : ℕ → Fam} {L S : Pts} {b : ℕ}
    (hq : InQ H) (hf : Frame A L S) (eq : H = A b ∪ R)
    (hl : Disjoint L (verts R)) (bs : b ∉ S) (st : Start R b S) : Nonempty (Window H) := by
  induction hm : R.card using Nat.strong_induction_on generalizing R A L S b with
  | _ n ih =>
    have hqR : InQ R := hq.mono (by rw [eq]; exact Finset.subset_union_right)
    obtain ⟨c,v,F,p,f,vs⟩ := first st hqR bs hf.size
    have bl : b ∉ L := Finset.disjoint_right.mp hl (subset_verts p.edge (by simp))
    have vl : v ∉ L := Finset.disjoint_right.mp hl (subset_verts p.edge (by simp))
    have hf' := hf.extend bl bs vl vs p.bv
    have hl' : Disjoint (insert b L) (verts F) :=
      Finset.disjoint_insert_left.mpr ⟨p.gone,hl.mono_right (verts_mono p.sub)⟩
    by_contra hn
    have st' := advance hqR hf eq hl st p f vs hn
    apply hn
    refine ih F.card (p.lt.trans_eq hm) hf' ?_ hl' f.free st' rfl
    rw [eq,p.shape]
    simp

end Descent
