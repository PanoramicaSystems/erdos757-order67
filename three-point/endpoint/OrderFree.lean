import Completion

/-!
Order-free version for the optional endpoint argument.
These proofs are identical to the named main modules with renamed structures
and with the unused strict order field deleted. Compare with generalized.py.
-/
namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

section
-- Divide.lean
structure Triad (H A B : Fam) (x y z : ℕ) : Prop where
  tight : State H (verts H) 0
  joined : Joined H
  eq : H = A ∪ B
  dis : Disjoint A B
  ca : 2 ≤ A.card
  cb : 2 ≤ B.card
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  inter : verts A ∩ verts B = {x,y,z}

namespace Triad
variable (k : Triad H A B x y z)
include k
lemma subA : A ⊆ H := by rw [k.eq]; exact Finset.subset_union_left
lemma subB : B ⊆ H := by rw [k.eq]; exact Finset.subset_union_right
lemma qa : InQ A := k.tight.q.mono k.subA
lemma qb : InQ B := k.tight.q.mono k.subB
lemma shared : ∀ i ∈ ({x,y,z} : Pts), i ∈ verts A ∧ i ∈ verts B := by
  rw [← k.inter]
  exact fun _ h => Finset.mem_inter.mp h
lemma ax : x ∈ verts A := (k.shared _ (by simp)).1
lemma ay : y ∈ verts A := (k.shared _ (by simp)).1
lemma az : z ∈ verts A := (k.shared _ (by simp)).1
lemma bx : x ∈ verts B := (k.shared _ (by simp)).2
lemma by' : y ∈ verts B := (k.shared _ (by simp)).2
lemma bz : z ∈ verts B := (k.shared _ (by simp)).2
lemma swap : Triad H B A x y z :=
  ⟨k.tight,k.joined,k.eq.trans (Finset.union_comm ..),k.dis.symm,k.cb,k.ca,k.xy,k.xz,k.yz,
    (Finset.inter_comm ..).trans k.inter⟩
lemma rot : Triad H A B y z x := by
  refine ⟨k.tight,k.joined,k.eq,k.dis,k.ca,k.cb,k.yz,k.xy.symm,k.xz.symm,?_⟩
  rw [k.inter]; ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
lemma flip : Triad H A B x z y := by
  refine ⟨k.tight,k.joined,k.eq,k.dis,k.ca,k.cb,k.xz,k.xy,k.yz.symm,?_⟩
  rw [k.inter]; ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
lemma vc : (verts H).card + 3 = (verts A).card + (verts B).card := by
  have h := Finset.card_union_add_card_inter (verts A) (verts B)
  rw [k.inter,show ({x,y,z} : Pts).card = 3 by simp [k.xy,k.xz,k.yz]] at h
  rwa [k.eq,verts_union]
lemma mc : H.card = A.card + B.card := by rw [k.eq,Finset.card_union_of_disjoint k.dis]

lemma saveOne (tx : Available A x) (ux : Available B x) : τ H < τ A + τ B := by
  obtain ⟨T,t,hx⟩ := tx
  obtain ⟨U,u,hx'⟩ := ux
  have h := save t.1 u.1 (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_subset_iff.mpr hx')
  rw [← k.eq,Finset.card_singleton,t.2,u.2] at h
  exact h

lemma savePair (t : Compatible A x y) (u : Compatible B x y) : τ H + 2 ≤ τ A + τ B := by
  obtain ⟨T,t,hx,hy⟩ := t
  obtain ⟨U,u,hx',hy'⟩ := u
  have h := save (V := {x,y}) t.1 u.1 (by simp [Finset.insert_subset_iff,hx,hy]) (by simp [Finset.insert_subset_iff,hx',hy'])
  rw [← k.eq,t.2,u.2,show ({x,y} : Pts).card = 2 by simp [k.xy]] at h
  exact h

lemma penalty (cost : τ H = τ A + τ B) (fx : Forced A x)
    (co : Compatible B x y) : Forced (del A {x}) y := by
  rintro ⟨T,t,hy⟩
  obtain ⟨U,u,hx',hy'⟩ := co
  have h := save (V := {x,y}) (restore t.1) u.1 (by simp [Finset.insert_subset_iff,hy]) (by simp [Finset.insert_subset_iff,hx',hy'])
  rw [← k.eq,u.2,show ({x,y} : Pts).card = 2 by simp [k.xy]] at h
  have := noSave k.qa fx
  have := t.2
  have := Finset.card_insert_le x T
  omega

variable [laws : Laws]
include laws

lemma costs (l : State A (verts A) s) (r' : State B (verts B) r) :
    τ H = τ A + τ B ∧ s + r = 9 := by
  have := k.vc
  have := k.mc
  have := k.tight.eq
  have := l.eq
  have := r'.eq
  have h := tau_union_le l.q.clean r'.q.clean
  rw [← k.eq] at h
  by_cases p : s = 0 ∧ r = 0
  · obtain ⟨rfl,rfl⟩ := p
    have := k.savePair (l.pair k.ax k.ay) (r'.pair k.bx k.by')
    omega
  omega

lemma orient (l : State A (verts A) s) (r' : State B (verts B) r) (le : r ≤ s) :
    Forced A x ∧ Forced A y ∧ Forced A z ∧ 7 ≤ s := by
  obtain ⟨cost,sum⟩ := k.costs l r'
  have each (i : ℕ) (hi : i ∈ ({x,y,z} : Pts)) : Forced A i := by
    obtain ⟨ha,hb⟩ := k.shared i hi
    intro av
    have b : Forced B i := by
      rintro ⟨U,u,hu⟩
      obtain ⟨T,t,ht⟩ := av
      have h := save t.1 u.1 (Finset.singleton_subset_iff.mpr ht) (Finset.singleton_subset_iff.mpr hu)
      rw [← k.eq,Finset.card_singleton,t.2,u.2] at h
      omega
    have := r'.charge hb b
    have := pos hb
    have other (j : ℕ) (hj : j ∈ ({x,y,z} : Pts)) (ne : i ≠ j) : Forced A j := by
      have hjb := (k.shared j hj).2
      have vj : Available B j := by
        by_contra f
        have := r'.two hb hjb ne b f
        omega
      rintro ⟨T,t,ht⟩
      obtain ⟨U,u,hu⟩ := vj
      have h := save t.1 u.1 (Finset.singleton_subset_iff.mpr ht) (Finset.singleton_subset_iff.mpr hu)
      rw [← k.eq,Finset.card_singleton,t.2,u.2] at h
      omega
    have xy := k.xy
    have xz := k.xz
    have yz := k.yz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · have := l.two k.ay k.az yz (other _ (by simp) xy) (other _ (by simp) xz)
      omega
    · have := l.two k.ax k.az xz (other _ (by simp) xy.symm) (other _ (by simp) yz)
      omega
    · have := l.two k.ax k.ay xy (other _ (by simp) xz.symm) (other _ (by simp) yz.symm)
      omega
  have a := each x (by simp)
  have b := each y (by simp)
  have c := each z (by simp)
  exact ⟨a,b,c,l.three k.ax k.ay k.az k.xy k.xz k.yz a b c⟩

lemma sparse (l : State A (verts A) s) (r' : State B (verts B) r) (fx : Forced A x) :
    ¬ (Compatible B x y ∧ Compatible B x z) := by
  rintro ⟨p,q⟩
  obtain ⟨cost,sum⟩ := k.costs l r'
  obtain ⟨m,h,eq⟩ := l.delete k.ax
  have := noSave l.q fx
  have := pos k.ax
  have := h.two (Finset.mem_erase.mpr ⟨k.xy.symm,k.ay⟩) (Finset.mem_erase.mpr ⟨k.xz.symm,k.az⟩)
    k.yz (k.penalty cost fx p) (k.flip.penalty cost fx q)
  omega

lemma notNine (l : State A (verts A) 9) (r' : State B (verts B) 0) (fx : Forced A x) : False :=
  k.sparse l r' fx ⟨r'.pair k.bx k.by',r'.pair k.bx k.bz⟩


lemma leafNoX (dx : deg B x = 1) : ({x,y,z} : Pts) ∉ B := by
  intro he
  let F := B.erase {x,y,z}
  have sub : F ⊆ H := (Finset.erase_subset ..).trans k.subB
  have n : F.Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_add_one he
    have := k.cb
    unfold F; omega)
  have p : (H \ F).Nonempty := ⟨_,Finset.mem_sdiff.mpr ⟨k.subB he,Finset.notMem_erase _ _⟩⟩
  apply k.tight.noBridge (x := y) (y := z) k.joined sub n p
  intro u h1 h2
  have nx : u ≠ x := by
    rintro rfl
    obtain ⟨f,hf,uf⟩ := mem_verts.mp h1
    obtain ⟨ne,hf⟩ := Finset.mem_erase.mp hf
    obtain ⟨g,_,_,uniq⟩ := LeafProof.unique_edge dx
    exact ne ((uniq f hf uf).trans (uniq _ he (by simp)).symm)
  obtain ⟨e,he',ue⟩ := mem_verts.mp h2
  obtain ⟨he',nf⟩ := Finset.mem_sdiff.mp he'
  have hu : u ∈ ({x,y,z} : Pts) := by
    rw [k.eq] at he'
    rcases Finset.mem_union.mp he' with ha|hb
    · rw [← k.inter]
      exact Finset.mem_inter.mpr ⟨subset_verts ha ue,verts_mono (Finset.erase_subset ..) h1⟩
    have : e = {x,y,z} := by by_contra ne; exact nf (Finset.mem_erase.mpr ⟨ne,hb⟩)
    rwa [← this]
  simpa [nx] using hu

lemma isolated (r' : State B (verts B) 1) (p : ¬ Compatible B x y)
    (q : ¬ Compatible B x z) : False := by
  have av := r'.avail (by decide) k.bx
  have fy := incompatible r'.q av p
  have fz := incompatible r'.q av q
  obtain ⟨m,h,eq⟩ := r'.delete k.bx
  have hy := Finset.mem_erase.mpr ⟨k.xy.symm,k.by'⟩
  have hz := Finset.mem_erase.mpr ⟨k.xz.symm,k.bz⟩
  have := av.drop r'.q.clean
  have := pos k.bx
  have := h.two hy hz k.yz fy fz
  have dx : deg B x = 1 := by omega
  obtain ⟨e,he,hx,_⟩ := LeafProof.unique_edge dx
  have sub : e ⊆ {x,y,z} := by
    intro u hu
    by_cases ux : u = x
    · simp [ux]
    have bu := neighbor r'.q av dx he hx hu
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have := h.three hy hz (Finset.mem_erase.mpr ⟨ux,subset_verts he hu⟩) k.yz
      (Ne.symm hn.2.1) (Ne.symm hn.2.2) fy fz bu
    omega
  have ee := Finset.eq_of_subset_of_card_le sub (by rw [r'.q.l3.card3 e he]; simp [k.xy,k.xz,k.yz])
  exact k.leafNoX dx (ee ▸ he)

lemma notEight (l : State A (verts A) 8) (r' : State B (verts B) 1)
    (fx : Forced A x) (fy : Forced A y) (fz : Forced A z) : False := by
  have symm (i j : ℕ) (h : Compatible B i j) : Compatible B j i := by
    obtain ⟨T,t,hi,hj⟩ := h
    exact ⟨T,t,hj,hi⟩
  have hx := k.sparse l r' fx
  have hy := k.rot.sparse l r' fy
  have hz := k.rot.rot.sparse l r' fz
  by_cases a : Compatible B x y
  · exact k.rot.rot.isolated r' (fun b => hx ⟨a,symm _ _ b⟩)
      (fun b => hy ⟨symm _ _ b,symm _ _ a⟩)
  by_cases b : Compatible B x z
  · exact k.rot.isolated r' (fun c => hz ⟨symm _ _ b,symm _ _ c⟩) (fun c => a (symm _ _ c))
  exact k.isolated r' a b
end Triad

structure Factored (H A B : Fam) (x y z : ℕ) : Prop extends Triad H A B x y z where
  left : State A (verts A) 7
  right : State B (verts B) 2
  fx : Forced A x
  fy : Forced A y
  fz : Forced A z

variable [laws : Laws]
include laws
lemma Triad.order (k : Triad H A B x y z) (l : State A (verts A) s)
    (r' : State B (verts B) r) (le : r ≤ s) : Factored H A B x y z := by
  obtain ⟨fx,fy,fz,lo⟩ := k.orient l r' le
  obtain ⟨_,sum⟩ := k.costs l r'
  have u : s = 7 ∨ s = 8 ∨ s = 9 := by omega
  rcases u with rfl|rfl|rfl
  · obtain rfl : r = 2 := by omega
    exact ⟨k,l,r',fx,fy,fz⟩
  · obtain rfl : r = 1 := by omega
    exact (k.notEight l r' fx fy fz).elim
  · obtain rfl : r = 0 := by omega
    exact (k.notNine l r' fx).elim

lemma orientTriad (k : Triad H A B x y z) :
    Factored H A B x y z ∨ Factored H B A x y z := by
  obtain ⟨s,l⟩ := state k.qa (Finset.Subset.refl _)
  obtain ⟨r,r'⟩ := state k.qb (Finset.Subset.refl _)
  exact (le_total r s).imp (k.order l r') (k.swap.order r' l)
end

section
-- Boundary.lean
lemma Factored.rot (o : Factored H A B x y z) : Factored H A B y z x :=
  ⟨o.toTriad.rot,o.left,o.right,o.fy,o.fz,o.fx⟩
lemma Factored.flip (o : Factored H A B x y z) : Factored H A B x z y :=
  ⟨o.toTriad.flip,o.left,o.right,o.fx,o.fz,o.fy⟩

variable [laws : Laws]
include laws

lemma Triad.detached (k : Triad H A B x y z) (sub : F ⊆ A) (n : F.Nonempty)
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

lemma Triad.bridge (k : Triad H A B x y z) (sub : F ⊆ A) (n : F.Nonempty)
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

lemma Factored.noX (o : Factored H A B x y z) : ({x,y,z} : Pts) ∉ B := by
  intro he
  have sub : insert ({x,y,z} : Pts) A ⊆ H := Finset.insert_subset (o.toTriad.subB he) o.toTriad.subA
  have g : verts (insert ({x,y,z} : Pts) A) ⊆ verts A := by
    intro i hi
    obtain ⟨e,he',ie⟩ := mem_verts.mp hi
    rcases Finset.mem_insert.mp he' with rfl|ha
    · exact (o.toTriad.shared i ie).1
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

lemma Factored.incompat (o : Factored H A B x y z) : ¬ Compatible B x y := by
  intro co
  have k := o.toTriad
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

lemma Factored.degree (o : Factored H A B x y z) :
    deg B x ≤ 2 ∧ Forced (del B {x}) y ∧ Forced (del B {x}) z := by
  have k := o.toTriad
  have av := o.right.avail (by decide) k.bx
  have fy := incompatible k.qb av o.incompat
  have fz := incompatible k.qb av o.flip.incompat
  obtain ⟨m,h,eq⟩ := o.right.delete k.bx
  have := av.drop k.qb.clean
  have := h.two (Finset.mem_erase.mpr ⟨k.xy.symm,k.by'⟩)
    (Finset.mem_erase.mpr ⟨k.xz.symm,k.bz⟩) k.yz fy fz
  exact ⟨by omega,fy,fz⟩
end

section
-- Crown.lean
variable [laws : Laws]
include laws

lemma Factored.gaps (o : Factored H A B x y z) :
    (verts A).card = A.card + 3 ∧ (verts B).card = B.card + 2 := by
  have u := o.toTriad
  obtain ⟨h,k,j,i,p⟩ := crown u.bx u.by' u.bz u.xy u.xz u.yz
  let P := pencil h k j i x y z
  let J := P ∪ B
  have q : InQ J := pencilQ u.qb p.nd p.fresh o.noX
  have low : τ B + 2 ≤ τ J := p.price q (Finset.Subset.refl _) o.incompat o.flip.incompat o.rot.incompat
  have sub := p.ground (E := B) (Finset.Subset.refl _)
  have v := p.vc
  have c := p.mc (E := B) (Finset.Subset.refl _)
  change J.card = _ at c
  have b := budget q sub
  have := o.right.eq
  have s : State J (({h,k,j,i} : Pts) ∪ verts B) 0 := ⟨q,sub,by omega⟩
  have r : ({k,j,i} : Pts) ∈ J := by simp [J,P,pencil]
  have jo : Joined J := by
    by_contra bad
    obtain ⟨F,f,n,nr,cl⟩ := isolate bad r
    have out : ∀ a ∈ ({k,j,i} : Pts), a ∉ verts F := fun a ha hv => nr (cl _ r a ha hv)
    have no : ∀ e ∈ P, e ∉ F := by
      intro e he hf
      simp only [P,pencil,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl
      · exact nr hf
      · exact out k (by simp) (subset_verts hf (by simp))
      · exact out j (by simp) (subset_verts hf (by simp))
      · exact out i (by simp) (subset_verts hf (by simp))
    have fb : F ⊆ B := fun _ he => (Finset.mem_union.mp (f he)).resolve_left (fun a => no _ a he)
    apply u.swap.detached fb n
    · intro m
      have a : ({h,k,x} : Pts) ∈ P := by simp [P,pencil]
      exact no _ a (cl _ (Finset.mem_union_left _ a) x (by simp) m)
    intro a ha e he ae
    exact Or.inl (cl e (Finset.mem_union_right _ he) a ae ha)
  have sj : State J (verts J) 0 := by rw [s.full (by decide)]; exact s
  have jg := sj.gapTight jo ⟨_,r⟩
  rw [s.full (by decide)] at jg
  have := u.vc
  have := u.mc
  have := u.tight.gapTight u.joined (Finset.card_pos.mp (by have := u.ca; omega))
  constructor <;> omega
end

section
-- Four.lean
lemma Triad.off (k : Triad H A B x y z) (sub : V ⊆ verts A)
    (u : x ∉ V) (v : y ∉ V) (w' : z ∉ V) : Disjoint (verts B) V := by
  apply Finset.disjoint_left.mpr
  intro i ib iv
  have h := Finset.mem_inter.mpr ⟨sub iv,ib⟩
  rw [k.inter] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  grind

variable [laws : Laws]
include laws

/-- The component away from the added leaf can only reach the host
through w and z. The original two-point cut theorem rules this out. -/
lemma Triad.fourJoined (k : Triad H A B x y z) (_he : ({x,y,w} : Pts) ∈ A) (a : ℕ) :
    Joined (insert {a,x,y} (A.erase {x,y,w})) := by
  by_contra bad
  obtain ⟨F,sub,n,out,closed⟩ := isolate bad (Finset.mem_insert_self ..)
  have fb : F ⊆ A.erase {x,y,w} := fun _ hf =>
    (Finset.mem_insert.mp (sub hf)).resolve_left (fun h => out (h ▸ hf))
  have nx : x ∉ verts F := fun h => out (closed _ (Finset.mem_insert_self ..) x (by simp) h)
  have ny : y ∉ verts F := fun h => out (closed _ (Finset.mem_insert_self ..) y (by simp) h)
  apply k.bridge (a := w) (b := z) (fb.trans (Finset.erase_subset ..)) n
  intro i hi m
  rcases m with u|u
  · simp only [Finset.mem_insert,Finset.mem_singleton] at u
    grind
  obtain ⟨e,ee,ie⟩ := mem_verts.mp u
  obtain ⟨ea,nf⟩ := Finset.mem_sdiff.mp ee
  by_cases h : e = {x,y,w}
  · rw [h] at ie
    simp only [Finset.mem_insert,Finset.mem_singleton] at ie
    grind
  exact (nf (closed e (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h,ea⟩)) i ie hi)).elim

lemma Factored.apart (o : Factored H A B x y z) : Apart A x y := by
  intro e he hx hy
  have k := o.toTriad
  obtain ⟨w,xw,yw,rfl⟩ := third k.qa he hx hy k.xy
  let D := A.erase {x,y,w}
  have sub : D ⊆ A := Finset.erase_subset .. 
  obtain ⟨cost,fx⟩ := absent k.qa o.fx he hx
  have fy := (absent k.qa o.fy he hy).2
  have mc : D.card + 1 = A.card := Finset.card_erase_add_one he
  have gap := o.gaps.1
  have l : Lock D (verts A) x y :=
    ⟨⟨k.qa.mono sub,verts_mono sub,by have := o.left.eq; change τ D = τ A at cost; omega⟩,
    k.ax,k.ay,k.xy,fx,fy⟩
  have bad : ¬ Compatible D z w := by
    rintro ⟨T,t,zt,wt⟩
    have b := addCover t.1 (hit (show w ∈ ({x,y,w} : Pts) by simp) wt)
    unfold D at b
    rw [Finset.insert_erase he] at b
    exact o.fz ⟨_,⟨b,t.2.trans cost⟩,zt⟩
  obtain ⟨t,g,p⟩ := l.openBlock (by omega) (fun a _ => k.fourJoined he a)
  have ps := p.toWhole.rem.used.trans (verts_mono sub)
  have zi : z ∈ Block.inside g := by
    by_contra nz
    have d := k.off ps p.ox p.oy nz
    apply k.tight.block (f := {x,y,w}) p.toWhole (sub.trans k.subA)
    intro f hf nf meet
    rw [k.eq] at hf
    rcases Finset.mem_union.mp hf with ha|hb
    · by_contra ne
      exact nf (Finset.mem_erase.mpr ⟨ne,ha⟩)
    exact (meet (d.mono_left (subset_verts hb))).elim
  have wi : w ∈ Block.inside g := by
    by_contra nw
    have hw := subset_verts he (show w ∈ ({x,y,w} : Pts) by simp)
    exact bad (p.mix zi (p.rest.other (Finset.mem_sdiff.mpr ⟨hw,nw⟩) xw yw))
  rcases p.dichotomy with both|ports
  · exact bad (p.bothIn zi wi both)
  let R := del D (Block.inside g)
  have n : R.Nonempty := by
    have := (p.toWhole.strip l.h (by decide)).2.2
    have := p.toWhole.count
    have u := p.rest.h.eq
    by_contra hn
    have eq : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change 3 * _ + R.card = 9 * τ R + 6 at u
    rw [eq,tau_empty,Finset.card_empty] at u
    omega
  apply k.bridge (a := x) (b := y) ((del_subset ..).trans sub) n
  intro i hi m
  have ni := Finset.disjoint_left.mp (verts_del_disjoint D (Block.inside g)) hi
  rcases m with u|u
  · simp only [Finset.mem_insert,Finset.mem_singleton] at u
    grind
  obtain ⟨f,hf,fi⟩ := mem_verts.mp u
  obtain ⟨ha,nf⟩ := Finset.mem_sdiff.mp hf
  by_cases e : f = {x,y,w}
  · rw [e] at fi
    simp only [Finset.mem_insert,Finset.mem_singleton] at fi
    grind
  have b := (p.toWhole.parts (Finset.mem_erase.mpr ⟨e,ha⟩)).resolve_left nf
  exact ports i (subset_verts b fi) ni
end

section
-- Seven.lean
variable [laws : Laws]
include laws
lemma Factored.seven (o : Factored H A B x y z) : (verts A).card = 7 := by
  have k := o.toTriad
  obtain ⟨a,b,c,i,j,l,r,nd,fr⟩ := fresh_seven (verts A)
  have f : Disjoint ({a,b,c} : Pts) (verts A) := fr.mono_left (by simp [Finset.insert_subset_iff])
  have fa : a ∉ verts A := Finset.disjoint_left.mp f (by simp)
  have fb : b ∉ verts A := Finset.disjoint_left.mp f (by simp)
  have all : [a,b,c,x,y,z].Nodup := by
    have x' := k.ax
    have y' := k.ay
    have z' := k.az
    have := k.xy
    have := k.xz
    have := k.yz
    simp [List.nodup_cons] at f nd ⊢
    grind
  let J := insert {c,a,b} (insert {b,x,z} (insert {a,x,y} A))
  obtain ⟨q,leaf,vc,mc⟩ := ThreeBad.attach k.qa k.ax k.ay k.az o.apart o.flip.apart f all
  change InQ J at q
  change deg J c = 1 at leaf
  change (verts J).card = _ at vc
  change J.card ≤ _ at mc
  have pr : τ A + 2 ≤ τ J := three_cost k.qa.clean o.fx o.fy o.fz f all
  obtain ⟨s,h⟩ := state q (Finset.Subset.refl _)
  have := h.positive leaf
  have := o.left.eq
  have := h.eq
  have gap := o.gaps.1
  obtain rfl : s = 1 := by omega
  obtain ⟨t,g,p⟩ := h.whole (by omega) leaf
  have top : ({c,a,b} : Pts) ∈ J := by simp [J]
  have arm1 : ({a,x,y} : Pts) ∈ J := by simp [J]
  have arm2 : ({b,x,z} : Pts) ∈ J := by simp [J]
  have de := p.leafAway h leaf top (by simp)
  have ao : a ∉ Block.inside g := Finset.disjoint_left.mp de (by simp)
  have bo : b ∉ Block.inside g := Finset.disjoint_left.mp de (by simp)
  have xi : x ∈ Block.inside g := by
    by_contra nx
    have n1 : ({a,x,y} : Pts) ∉ Block.edges g t := fun u =>
      nx (Whole.oneOutside (x := a) (y := x) u (by simp) (by simp) (fun e => fa (e.symm ▸ k.ax)) ao)
    have n2 : ({b,x,z} : Pts) ∉ Block.edges g t := fun u =>
      nx (Whole.oneOutside (x := b) (y := x) u (by simp) (by simp) (fun e => fb (e.symm ▸ k.ax)) bo)
    have sub : Block.edges g t ⊆ A := by
      intro e he
      have m := p.sub he
      simp only [J,Finset.mem_insert] at m
      rcases m with rfl|rfl|rfl|m
      · exact ((mem_inc.mp (p.rem.contact he)).2 de).elim
      · exact (n2 he).elim
      · exact (n1 he).elim
      exact m
    have r' := p.ofSub (show A ⊆ J by unfold J; exact
      ((Finset.subset_insert ..).trans (Finset.subset_insert ..)).trans (Finset.subset_insert ..)) sub
    have d := k.off r'.rem.used nx (Finset.disjoint_left.mp (p.away arm1 n1) (by simp))
      (Finset.disjoint_left.mp (p.away arm2 n2) (by simp))
    apply k.tight.block (f := ∅) r' k.subA
    intro e he ne hi
    rw [k.eq] at he
    exact (hi (d.mono_left (subset_verts ((Finset.mem_union.mp he).resolve_left ne)))).elim
  have b1 := p.on arm1 (by simp) xi
  have b2 := p.on arm2 (by simp) xi
  have iso : ∀ u ∈ ({a,b} : Pts), deg (del J (Block.inside g)) u = 1 := by
    intro u hu
    have un : u ∉ verts A := Finset.disjoint_left.mp f (by simp at hu; rcases hu with rfl|rfl <;> simp)
    apply peelLeaf p top de (Finset.mem_insert_of_mem hu)
    intro e he ue
    simp only [J,Finset.mem_insert] at he
    rcases he with rfl|rfl|rfl|m
    · exact Or.inl rfl
    · exact Or.inr b2
    · exact Or.inr b1
    exact (un (subset_verts m ue)).elim
  obtain ⟨s',_,v⟩ := p.strip h (by decide)
  have full := s'.full (by decide)
  have cnt := p.count
  have g2 : (verts (del J (Block.inside g))).card = (del J (Block.inside g)).card + 2 := by
    rw [full]; omega
  have u := Finset.card_le_card p.rem.used
  have bigA := k.qa.gap A (Finset.Subset.refl _) (Finset.card_pos.mp (by have := k.ca; omega))
  have ta := o.left.eq
  have ab : a ≠ b := by clear * - all; simp [List.nodup_cons] at all; grind
  by_contra hn
  have gt : 3 < (verts (del J (Block.inside g))).card := by rw [full]; omega
  exact leaves_separate s'.q g2 gt (iso a (by simp)) (iso b (by simp)) ab _
    (mem_del.mpr ⟨top,de⟩) (by simp) (by simp)
end

end Descent.Forward
