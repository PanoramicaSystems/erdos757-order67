module

public import FourSupport
public import FourPair
public import CycleBasic
public import CubicExists

/-!
Pan Arabica Systems, private, 12 December 2026.
Choosing a three-corner edge adjacent to a cubic point. The exterior marks
are distinct by separation of leaves under any cubic deletion.
-/
@[expose] public section
open E757
namespace PA757.Four
open Cycles

variable {α : Type*} [DecidableEq α] {H R : System α}
    {x u v w i a j b p t : α}

structure Candidate (H : System α) (x u v w : α) : Prop where
  min : Minimum H
  cd : CubicDeletion H
  low : Low α H.card (H.card+1)
  tools : SmallTools α H.card (H.card+1)
  base : ({u,v,w} : Finset α) ∈ H
  du : deg H u = 2
  dv : deg H v = 2
  dw : deg H w = 2
  dx : deg H x = 3
  adj : (adjGraph H).Adj x u

theorem candidate (h : Minimum H) (cd : CubicDeletion H)
    (hl : Low α H.card (H.card+1)) (ht : SmallTools α H.card (H.card+1))
    (hn : ¬ No222 H) : ∃ x u v w, Candidate H x u v w := by
  classical
  let F := H.filter fun e => ∀ y ∈ e, deg H y = 2
  have hs : F ⊆ H := Finset.filter_subset _ _
  have hf : F.Nonempty := by
    unfold No222 at hn
    push Not at hn
    obtain ⟨a,b,c,he,da,db,dc,-⟩ := hn
    refine ⟨{a,b,c},Finset.mem_filter.mpr ⟨he,?_⟩⟩
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> assumption
  have two : ∀ y ∈ verts F, deg H y = 2 := by
    intro y hy
    obtain ⟨e,he,hy⟩ := in_verts_iff.mp hy
    exact (Finset.mem_filter.mp he).2 _ hy
  have hcl : ¬ IsClosedIn H F := by
    intro hc
    have heq := h.free.connected.eq_of_closed hc hf
    obtain ⟨x,dx⟩ := h.cubic
    have hx : x ∈ verts F := by rw [heq]; exact mem_verts_of_deg_pos (by omega)
    have := two x hx
    omega
  by_contra no
  apply hcl
  refine ⟨hs,?_⟩
  intro e he hmeet
  obtain ⟨u,hue,hu⟩ := Finset.not_disjoint_iff.mp hmeet
  obtain ⟨f,hf',huf⟩ := in_verts_iff.mp hu
  obtain ⟨v,w,-,-,-,heq⟩ := exists_eq_triple (h.allowed.inA.1.card3 f (hs hf')) huf
  have hbase : ({u,v,w} : Finset α) ∈ H := heq ▸ hs hf'
  have dv := two v (mem_verts_of_mem hf' (by simp [heq]))
  have dw := two w (mem_verts_of_mem hf' (by simp [heq]))
  have du := two u hu
  apply Finset.mem_filter.mpr
  refine ⟨he,?_⟩
  intro x hx
  have hx' := one_le_deg (mem_verts_of_mem he hx)
  have dx := h.allowed.subcubic x
  have nd := (hl h.allowed h.free (Nat.lt_succ_self _)).noLeaf h.negative.le x
  by_contra hn'
  have d : deg H x = 3 := by omega
  exact no ⟨x,u,v,w,h,cd,hl,ht,hbase,du,dv,dw,d,inc he hx hue (unequal_deg d du)⟩

namespace Candidate
variable (h : Candidate H x u v w)
include h

theorem base_kept : ({u,v,w} : Finset α) ∈ del H {x} :=
  mem_del_of_not_mem h.base (by simp [unequal_deg h.dx h.du,
    unequal_deg h.dx h.dv,unequal_deg h.dx h.dw])

theorem du' : deg (del H {x}) u = 1 := by
  have ht := neighbor_loss h.min.allowed.inA.1 h.adj
  have := h.du
  omega

theorem corners {t : α} (ht : t ∈ ({u,v,w} : Finset α)) (ut : u ≠ t)
    (dt : deg H t = 2) : deg (del H {x}) t = 2 := by
  have hm := deg_mono (del_subset H {x}) t
  have hp := one_le_deg (mem_verts_of_mem h.base_kept ht)
  by_contra hn
  have hd : deg (del H {x}) t = 1 := by omega
  have hs := h.min.separateLeaves h.cd h.dx h.base_kept h.base_kept (by simp) ht ut h.du' hd
  exact Finset.disjoint_left.mp hs ht ht


theorem dv' : deg (del H {x}) v = 2 :=
  h.corners (by simp) (triple_ne h.min.allowed.inA.1 h.base).1 h.dv

theorem dw' : deg (del H {x}) w = 2 :=
  h.corners (by simp) (triple_ne h.min.allowed.inA.1 h.base).2.1 h.dw

theorem prepare [Infinite α] :
    ∃ R i a j b, Support (del H {x}) R u v w i a j b H.card := by
  have hx := h.cd x h.dx
  exact ⟨_,support h.min.earlier h.low (h.min.allowed.mono (del_subset H {x}))
    hx.free hx.card_eq.le hx.potential h.base_kept h.du' h.dv' h.dw'⟩

theorem apart (s : Support (del H {x}) R u v w i a j b H.card)
    (ht : t ∈ ({i,a} : Finset α)) (ht' : t ∈ ({j,b} : Finset α)) : False := by
  have hl := s.cut.edges.2.1
  have hr := s.cut.edges.2.2
  have htR : t ∈ verts R := s.sub (by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht ⊢
    tauto)
  have hg : t ∉ ({u,v,w} : Finset α) := by
    rw [← s.gone]
    exact fun ht => (Finset.mem_sdiff.mp ht).2 htR
  have h₁ : ({v,i,a} : Finset α) ∈ del H {x} \ R := by rw [s.cut.lost]; simp
  have h₂ : ({w,j,b} : Finset α) ∈ del H {x} \ R := by rw [s.cut.lost]; simp
  have hd := two_le_deg h₁ h₂ (Finset.mem_insert_of_mem ht)
    (Finset.mem_insert_of_mem ht') s.cut.distinct.2.2
  have d₁ := one_le_deg htR
  have d₂ := deg_split s.cut.sub.1 t
  have d₃ := deg_mono (del_subset H {x}) t
  have d₄ := h.min.allowed.subcubic t
  have dt : deg H t = 3 := by omega
  have hv := neighbor_loss h.min.allowed.inA.1
    (inc (del_subset H {x} hl) (Finset.mem_insert_of_mem ht) (by simp) (unequal_deg dt h.dv))
  have hw := neighbor_loss h.min.allowed.inA.1
    (inc (del_subset H {x} hr) (Finset.mem_insert_of_mem ht') (by simp) (unequal_deg dt h.dw))
  have he := mem_del_of_not_mem h.base hg
  have nv := h.dv
  have nw := h.dw
  have hs := h.min.separateLeaves h.cd dt he he (by simp) (by simp)
    (triple_ne h.min.allowed.inA.1 h.base).2.2 (by omega) (by omega)
  exact Finset.disjoint_left.mp hs (show u ∈ _ by simp) (by simp)


theorem distinct (s : Support (del H {x}) R u v w i a j b H.card) : D4 i a j b := by
  obtain ⟨_,_,ia⟩ := triple_ne s.k_allowed.inA.1 s.cut.edges.2.1
  obtain ⟨_,_,jb⟩ := triple_ne s.k_allowed.inA.1 s.cut.edges.2.2
  have n : ∀ {y z}, y ∈ ({i,a} : Finset α) → z ∈ ({j,b} : Finset α) → y ≠ z :=
    fun {_ _} hy hz he => h.apart s hy (he.symm ▸ hz)
  exact ⟨ia,n (by simp) (by simp),n (by simp) (by simp),n (by simp) (by simp),
    n (by simp) (by simp),jb⟩

theorem residue (s : Support (del H {x}) R u v w i a j b H.card) :
    Residue R {i,a,j,b} H.card := by
  obtain ⟨ia,ij,ib,aj,ab,jb⟩ := h.distinct s
  exact s.residue h.min.earlier (Finset.card_eq_four.mpr ⟨i,a,j,b,ia,ij,ib,aj,ab,jb,rfl⟩)

end Candidate

namespace Support
variable {K : System α} {M : ℕ} {i' a' j' b' r s : α}
variable (h : Support K R u v w i a j b M)
include h

theorem permute (hi : ({i',a'} : Finset α) = {i,a}) (hj : ({j',b'} : Finset α) = {j,b}) :
    Support K R u v w i' a' j' b' M := by
  refine ⟨h.k_allowed,?_,h.gone,h.size,h.connected,h.potential,h.sufficient,?_⟩
  · rw [hi,hj]
    exact h.cut
  · have pair : ∀ y z c d : α, ({y,z,c,d} : Finset α) = {y,z} ∪ {c,d} :=
      fun _ _ _ _ => by ext; simp; tauto
    rw [h.ends,pair,pair i',hi,hj]

theorem across (hr : r ∈ ({i,a,j,b} : Finset α)) (hs : s ∈ ({i,a,j,b} : Finset α))
    (he : ({r,s,p} : Finset α) ∈ R) :
    (r ∈ ({i,a} : Finset α) ∧ s ∈ ({j,b} : Finset α)) ∨
    (s ∈ ({i,a} : Finset α) ∧ r ∈ ({j,b} : Finset α)) := by
  have hd := triple_ne (h.k_allowed.mono h.cut.sub.1).inA.1 he
  have n : ∀ {e}, e ∈ K \ R → r ∈ e → s ∈ e → False := by
    intro e hh hre hse
    obtain ⟨heK,hn⟩ := Finset.mem_sdiff.mp hh
    have eq := eq_of_two_common h.k_allowed.inA.1 (h.cut.sub.1 he) heK hd.1
      (by simp) (by simp) hre hse
    exact hn (eq ▸ he)
  have nl : r ∈ ({i,a} : Finset α) → s ∈ ({i,a} : Finset α) → False :=
    fun hr hs => n (e := {v,i,a}) (by rw [h.cut.lost]; simp)
      (Finset.mem_insert_of_mem hr) (Finset.mem_insert_of_mem hs)
  have nr : r ∈ ({j,b} : Finset α) → s ∈ ({j,b} : Finset α) → False :=
    fun hr hs => n (e := {w,j,b}) (by rw [h.cut.lost]; simp)
      (Finset.mem_insert_of_mem hr) (Finset.mem_insert_of_mem hs)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr hs nl nr ⊢
  tauto


private theorem orient (hr : r ∈ ({i,a} : Finset α)) (hs : s ∈ ({j,b} : Finset α))
    (he : ({r,s,p} : Finset α) ∈ R) :
    ∃ i a j b, Support K R u v w i a j b M ∧ ({i,j,p} : Finset α) ∈ R := by
  have order : ∀ {m n y : α}, y ∈ ({m,n} : Finset α) → ∃ z, ({y,z} : Finset α) = {m,n} := by
    intro m n y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact ⟨_,rfl⟩
    · exact ⟨_,Finset.pair_comm _ _⟩
  obtain ⟨a',hi⟩ := order hr
  obtain ⟨b',hj⟩ := order hs
  exact ⟨r,a',s,b',h.permute hi hj,he⟩

theorem order (hi : Residue R {i,a,j,b} M) :
    ∃ i a j b p, Support K R u v w i a j b M ∧ ({i,j,p} : Finset α) ∈ R := by
  obtain ⟨r,hr,s,hs,p,he⟩ := hi.adjacent
  have ht : ∃ i a j b, Support K R u v w i a j b M ∧ ({i,j,p} : Finset α) ∈ R := by
    rcases h.across hr hs he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact h.orient h₁ h₂ he
    · exact h.orient h₁ h₂ (t12 he)
  obtain ⟨i',a',j',b',hh⟩ := ht
  exact ⟨i',a',j',b',p,hh⟩
end Support

structure Layout (H R L D B : System α) (x u v w i a j b p q : α) : Prop where
  source : Candidate H x u v w
  arm : Support (del H {x}) R u v w i a j b H.card
  pieces : Parts R L D B {i,a,j,b} i j p q H.card

theorem Candidate.layout [Infinite α] (h : Candidate H x u v w) :
    ∃ R L D B i a j b p q, Layout H R L D B x u v w i a j b p q := by
  obtain ⟨R,i,a,j,b,s⟩ := h.prepare
  obtain ⟨i',a',j',b',p,s',he⟩ := s.order (h.residue s)
  obtain ⟨q,hq⟩ := Infinite.exists_notMem_finset (verts R)
  let L := insert {i',j',q} (R.erase {i',j',p})
  have hr : Replacement R L {i',a',j',b'} i' j' p q H.card :=
    ⟨h.residue s',by simp,by simp,he,hq,rfl⟩
  obtain ⟨D,B,hparts⟩ := hr.parts h.low h.tools
  exact ⟨R,L,D,B,i',a',j',b',p,q,h,s',hparts⟩

end PA757.Four
