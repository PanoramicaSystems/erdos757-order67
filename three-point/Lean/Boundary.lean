import Divide

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}

lemma isolate (h : ¬ Joined E) (_he : e ∈ E) :
    ∃ F ⊆ E, F.Nonempty ∧ e ∉ F ∧
      ∀ f ∈ E, ∀ i ∈ f, i ∈ verts F → f ∈ F := by
  unfold Joined at h
  push Not at h
  obtain ⟨A,sub,n,p,d⟩ := h
  by_cases ha : e ∈ A
  · refine ⟨E \ A,Finset.sdiff_subset,p,fun u => (Finset.mem_sdiff.mp u).2 ha,?_⟩
    intro f hf i hi hv
    exact Finset.mem_sdiff.mpr ⟨hf,fun a => Finset.disjoint_left.mp d (subset_verts a hi) hv⟩
  refine ⟨A,sub,n,ha,?_⟩
  intro f hf i hi hv
  by_contra u
  exact Finset.disjoint_left.mp d hv (subset_verts (Finset.mem_sdiff.mpr ⟨hf,u⟩) hi)

lemma joinedSmall (q : InQ E) (gap : (verts E).card ≤ E.card + 3) : Joined E := by
  intro F sub n p d
  have := q.gap F sub n
  have := q.gap _ Finset.sdiff_subset p
  have := Finset.card_sdiff_add_card_eq_card sub
  have := LeafProof.split_verts sub d
  omega

lemma third (q : InQ E) (he : e ∈ E) (hx : x ∈ e) (hy : y ∈ e) (ne : x ≠ y) :
    ∃ w, x ≠ w ∧ y ≠ w ∧ e = {x,y,w} := by
  have a := Finset.card_erase_add_one hx
  have b := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ne.symm,hy⟩)
  have := q.l3.card3 _ he
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp (show ((e.erase x).erase y).card = 1 by omega)
  have m : w ∈ (e.erase x).erase y := by rw [hw]; simp
  obtain ⟨wy,m⟩ := Finset.mem_erase.mp m
  have wx := (Finset.mem_erase.mp m).1
  refine ⟨w,wx.symm,wy.symm,?_⟩
  rw [← hw, Finset.insert_erase (Finset.mem_erase.mpr ⟨ne.symm,hy⟩),Finset.insert_erase hx]

lemma residualPair (q : InQ E) (he : e ∈ E) (hx : x ∈ e) :
    ∃ y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ e = {x,y,z} := by
  have := Finset.card_erase_add_one hx
  have := q.l3.card3 _ he
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (e.erase x).card by omega)
  obtain ⟨n,hy⟩ := Finset.mem_erase.mp hy
  obtain ⟨z,u,v,h⟩ := third q he hx hy n.symm
  exact ⟨y,z,n.symm,u,v,h⟩

lemma Oriented.rot (o : Oriented H A B x y z) : Oriented H A B y z x :=
  ⟨o.toCut.rot,o.left,o.right,o.fy,o.fz,o.fx⟩
lemma Oriented.flip (o : Oriented H A B x y z) : Oriented H A B x z y :=
  ⟨o.toCut.flip,o.left,o.right,o.fx,o.fz,o.fy⟩

variable [laws : Laws]
include laws

lemma Cut.detached (k : Cut H A B x y z) (sub : F ⊆ A) (n : F.Nonempty)
    (avoid : x ∉ verts F)
    (link : ∀ i ∈ verts F, ∀ e ∈ A, i ∈ e → e ∈ F ∨ i = y ∨ i = z) : False := by
  have p : (H \ F).Nonempty := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < B.card by have := k.cb; omega)
    exact ⟨e,Finset.mem_sdiff.mpr ⟨k.subB he,fun u => Finset.disjoint_left.mp k.dis (sub u) he⟩⟩
  apply k.tight.noBridge (x := y) (y := z) k.joined (sub.trans k.subA) n p
  intro i hi hi'
  obtain ⟨e,he,ie⟩ := mem_verts.mp hi'
  obtain ⟨he,nf⟩ := Finset.mem_sdiff.mp he
  rw [k.eq] at he
  rcases Finset.mem_union.mp he with ha|hb
  · exact (link i hi e ha ie).resolve_left nf
  have h := Finset.mem_inter.mpr ⟨verts_mono sub hi,subset_verts hb ie⟩
  rw [k.inter] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  exact h.resolve_left (fun eq => avoid (eq ▸ hi))

lemma Cut.bridge (k : Cut H A B x y z) (sub : F ⊆ A) (n : F.Nonempty)
    (link : ∀ i ∈ verts F, (i ∈ ({x,y,z} : Pts) ∨ i ∈ verts (A \ F)) → i = a ∨ i = b) : False := by
  have p : (H \ F).Nonempty := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < B.card by have := k.cb; omega)
    exact ⟨e,Finset.mem_sdiff.mpr ⟨k.subB he,fun u => Finset.disjoint_left.mp k.dis (sub u) he⟩⟩
  apply k.tight.noBridge (x := a) (y := b) k.joined (sub.trans k.subA) n p
  intro i hi hi'
  apply link i hi
  obtain ⟨e,he,ie⟩ := mem_verts.mp hi'
  obtain ⟨he,nf⟩ := Finset.mem_sdiff.mp he
  rw [k.eq] at he
  rcases Finset.mem_union.mp he with ha|hb
  · exact Or.inr (subset_verts (Finset.mem_sdiff.mpr ⟨ha,nf⟩) ie)
  left
  rw [← k.inter]
  exact Finset.mem_inter.mpr ⟨verts_mono sub hi,subset_verts hb ie⟩

lemma Oriented.noX (o : Oriented H A B x y z) : ({x,y,z} : Pts) ∉ B := by
  intro he
  have sub : insert ({x,y,z} : Pts) A ⊆ H := Finset.insert_subset (o.toCut.subB he) o.toCut.subA
  have g : verts (insert ({x,y,z} : Pts) A) ⊆ verts A := by
    intro i hi
    obtain ⟨e,he',ie⟩ := mem_verts.mp hi
    rcases Finset.mem_insert.mp he' with rfl|ha
    · exact (o.toCut.shared i ie).1
    exact subset_verts ha ie
  have q := o.tight.q.mono sub
  have := budget q g
  have := o.left.eq
  have := Finset.card_insert_le ({x,y,z} : Pts) A
  obtain ⟨T,t⟩ := q.clean.opt
  have m := opt (t.1.mono (Finset.subset_insert ({x,y,z} : Pts) A)) (by have := t.2; omega)
  obtain ⟨u,h⟩ := t.1 _ (Finset.mem_insert_self ..)
  obtain ⟨h,uT⟩ := Finset.mem_inter.mp h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact o.fx ⟨_,m,uT⟩
  · exact o.fy ⟨_,m,uT⟩
  · exact o.fz ⟨_,m,uT⟩

lemma Oriented.incompat (o : Oriented H A B x y z) : ¬ Compatible B x y := by
  intro co
  have k := o.toCut
  have fy := k.penalty (k.costs o.left o.right).1 o.fx co
  obtain ⟨m,h,eq⟩ := o.left.delete k.ax
  have := noSave k.qa o.fx
  have := pos k.ax
  have hy := Finset.mem_erase.mpr ⟨k.xy.symm,k.ay⟩
  have := h.charge hy fy
  have dx : deg A x = 1 := by omega
  have dy : deg (del A {x}) y = 0 := by omega
  obtain ⟨e,he,hx,uniq⟩ := LeafProof.unique_edge dx
  have hy' : y ∈ e := by
    obtain ⟨f,hf,yf⟩ := mem_verts.mp k.ay
    by_cases a : x ∈ f
    · rwa [← uniq f hf a]
    have := pos (subset_verts (memD.mpr ⟨hf,a⟩) yf)
    omega
  obtain ⟨w,xw,yw,rfl⟩ := third k.qa he hx hy' k.xy
  have wz : w ≠ z := by
    rintro rfl
    obtain ⟨T,t⟩ := k.qa.clean.opt
    obtain ⟨i,hi⟩ := t.1 _ he
    obtain ⟨u,v⟩ := Finset.mem_inter.mp hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at u
    rcases u with rfl|rfl|rfl
    · exact o.fx ⟨_,t,v⟩
    · exact o.fy ⟨_,t,v⟩
    · exact o.fz ⟨_,t,v⟩
  have io : y ∉ verts (del A {x}) := fun a => (pos a).ne' dy
  obtain ⟨sub,c⟩ := h.removeIso hy io
  have g : State (del A {x}) (((verts A).erase x).erase y) 0 := ⟨h.q,sub,by have := h.eq; omega⟩
  have hw := subset_verts he (show w ∈ ({x,y,w} : Pts) by simp)
  obtain ⟨T,t,wt,zt⟩ := g.pair
    (Finset.mem_erase.mpr ⟨yw.symm,Finset.mem_erase.mpr ⟨xw.symm,hw⟩⟩)
    (Finset.mem_erase.mpr ⟨k.yz.symm,Finset.mem_erase.mpr ⟨k.xz.symm,k.az⟩⟩)
  apply o.fz
  refine ⟨T,⟨?_,by have := t.2; omega⟩,zt⟩
  intro f hf
  by_cases a : x ∈ f
  · rw [uniq f hf a]
    exact hit (by simp) wt
  exact t.1 _ (memD.mpr ⟨hf,a⟩)

lemma Oriented.degree (o : Oriented H A B x y z) :
    deg B x ≤ 2 ∧ Forced (del B {x}) y ∧ Forced (del B {x}) z := by
  have k := o.toCut
  have av := o.right.avail (by decide) k.bx
  have fy := incompatible k.qb av o.incompat
  have fz := incompatible k.qb av o.flip.incompat
  obtain ⟨m,h,eq⟩ := o.right.delete k.bx
  have := av.drop k.qb.clean
  have := h.two (Finset.mem_erase.mpr ⟨k.xy.symm,k.by'⟩)
    (Finset.mem_erase.mpr ⟨k.xz.symm,k.bz⟩) k.yz fy fz
  exact ⟨by omega,fy,fz⟩

