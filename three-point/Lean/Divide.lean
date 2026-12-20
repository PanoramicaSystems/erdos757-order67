import Charges

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}

structure Cut (H A B : Fam) (x y z : ℕ) : Prop where
  tight : State H (verts H) 0
  joined : Joined H
  big : 14 < (verts H).card
  eq : H = A ∪ B
  dis : Disjoint A B
  ca : 2 ≤ A.card
  cb : 2 ≤ B.card
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  inter : verts A ∩ verts B = {x,y,z}

namespace Cut
variable (k : Cut H A B x y z)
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
lemma swap : Cut H B A x y z :=
  ⟨k.tight,k.joined,k.big,k.eq.trans (Finset.union_comm ..),k.dis.symm,k.cb,k.ca,k.xy,k.xz,k.yz,
    (Finset.inter_comm ..).trans k.inter⟩
lemma rot : Cut H A B y z x := by
  refine ⟨k.tight,k.joined,k.big,k.eq,k.dis,k.ca,k.cb,k.yz,k.xy.symm,k.xz.symm,?_⟩
  rw [k.inter]; ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
lemma flip : Cut H A B x z y := by
  refine ⟨k.tight,k.joined,k.big,k.eq,k.dis,k.ca,k.cb,k.xz,k.xy,k.yz.symm,?_⟩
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
end Cut

structure Oriented (H A B : Fam) (x y z : ℕ) : Prop extends Cut H A B x y z where
  left : State A (verts A) 7
  right : State B (verts B) 2
  fx : Forced A x
  fy : Forced A y
  fz : Forced A z

variable [laws : Laws]
include laws
lemma Cut.order (k : Cut H A B x y z) (l : State A (verts A) s)
    (r' : State B (verts B) r) (le : r ≤ s) : Oriented H A B x y z := by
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

lemma orientCut (k : Cut H A B x y z) :
    Oriented H A B x y z ∨ Oriented H B A x y z := by
  obtain ⟨s,l⟩ := state k.qa (Finset.Subset.refl _)
  obtain ⟨r,r'⟩ := state k.qb (Finset.Subset.refl _)
  exact (le_total r s).imp (k.order l r') (k.swap.order r' l)
