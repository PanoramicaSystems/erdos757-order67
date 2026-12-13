module

public import CrossAux

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Ordering the terminals at the two components of a cubic corner deletion.
-/

@[expose] public section

open E757
namespace PA757.Cross

variable {α : Type*} [DecidableEq α] {H F A B : System α}
  {x v y p q r s z : α} {e T W : Finset α}

structure Dual (H : System α) (x v y : α) (A B : System α) : Prop where
  ha : InA H
  hav : Available H v
  dx : deg H x = 1
  dv : deg H v = 3
  ne : A ≠ B
  eq : comps (del H {v}) = {A,B}
  left : A ∈ comps (del H {v})
  right : B ∈ comps (del H {v})
  yA : y ∈ verts A
  elsewhere : ∃ t ∈ verts B, 0 < remark H (del H {v}) 0 t
  available : ∀ C ∈ comps (del H {v}), ∀ t ∈ verts C, Available C t
  take : ∀ {C : System α} {z a b : α}, C ∈ comps (del H {v}) →
    z ∈ verts C → a ∈ verts C → b ∈ verts C →
    0 < remark H (del H {v}) 0 z → {v,a,b} ∈ H →
    ∃ T, IsTauSet C T ∧ z ∈ T ∧ (a ∈ T ∨ b ∈ T)
  survive : ∀ t, t ∈ verts H → t ≠ v → t ≠ x → t ∈ verts A ∨ t ∈ verts B

namespace Dual

variable (h : Dual H x v y A B)

include h in
theorem impossible (hs : Star3 H v x y p r q s)
    (ht : IsTauSet A T) (hw : IsTauSet B W) (hy : y ∈ T)
    (hp : (p ∈ T ∨ r ∈ T) ∨ (p ∈ W ∨ r ∈ W))
    (hq : (q ∈ T ∨ s ∈ T) ∨ (q ∈ W ∨ s ∈ W)) : False := by
  apply blocks hs h.ha h.hav (comp_glue (h.ha.mono (del_subset H {v})) h.eq h.ne ht hw)
    (Finset.mem_union_left _ hy)
  · simp only [Finset.mem_union]; tauto
  · simp only [Finset.mem_union]; tauto

include h in
theorem standard (hs : Star3 H v x y p r q s) :
    (p ∈ verts A ∨ p ∈ verts B) ∧ (r ∈ verts A ∨ r ∈ verts B) ∧
    (q ∈ verts A ∨ q ∈ verts B) ∧ (s ∈ verts A ∨ s ∈ verts B) := by
  obtain ⟨⟨_,_,vp,vr,vq,vs⟩,⟨_,xp,xr,xq,xs⟩,_⟩ := hs.distinct h.ha.1
  exact ⟨h.survive p (mem_verts_of_mem hs.mem₂ (by simp)) vp.symm xp.symm,
    h.survive r (mem_verts_of_mem hs.mem₂ (by simp)) vr.symm xr.symm,
    h.survive q (mem_verts_of_mem hs.mem₃ (by simp)) vq.symm xq.symm,
    h.survive s (mem_verts_of_mem hs.mem₃ (by simp)) vs.symm xs.symm⟩

include h in
theorem cross_first (hs : Star3 H v x y p r q s) :
    (p ∈ verts A ∧ r ∈ verts B) ∨ (r ∈ verts A ∧ p ∈ verts B) := by
  obtain ⟨hp,hr,hq,hS⟩ := h.standard hs
  have hy := mark_at h.left h.yA hs.mem₁ (by simp) (by simp)
  rcases hp with hp|hp <;> rcases hr with hr|hr
  · obtain ⟨T,ht,hyt,hpt⟩ := h.take h.left h.yA hp hr hy hs.mem₂
    obtain ⟨t,htb,hm⟩ := h.elsewhere
    have htF := verts_mono (isClosedIn_of_mem_comps h.right).1 htb
    have hne : t ∉ verts A := fun hta =>
      Finset.disjoint_left.mp (disjoint_verts_of_comps h.left h.right h.ne) hta htb
    obtain ⟨W,hw,htw⟩ := h.available _ h.right _ htb
    refine (h.impossible hs ht hw hyt (Or.inl hpt) (Or.inr ?_)).elim
    rcases (marked h.ha hs h.dx t htF).mp hm with e|e|e|e|e
    · exact (hne (e.symm ▸ h.yA)).elim
    · exact (hne (e.symm ▸ hp)).elim
    · exact (hne (e.symm ▸ hr)).elim
    · exact Or.inl (e ▸ htw)
    · exact Or.inr (e ▸ htw)
  · exact Or.inl ⟨hp,hr⟩
  · exact Or.inr ⟨hr,hp⟩
  · obtain ⟨T,ht,hyt⟩ := h.available _ h.left _ h.yA
    rcases hq with hq|hq
    · rcases hS with hS|hS
      · obtain ⟨T',ht',hyt',hqt'⟩ := h.take h.left h.yA hq hS hy hs.mem₃
        obtain ⟨W,hw,hpw⟩ := h.available _ h.right _ hp
        exact (h.impossible hs ht' hw hyt' (Or.inr (Or.inl hpw)) (Or.inl hqt')).elim
      · obtain ⟨W,hw,hsw,hpw⟩ := h.take h.right hS hp hr
          (mark_at h.right hS hs.mem₃ (by simp) (by simp)) hs.mem₂
        exact (h.impossible hs ht hw hyt (Or.inr hpw) (Or.inr (Or.inr hsw))).elim
    · obtain ⟨W,hw,hqw,hpw⟩ := h.take h.right hq hp hr
        (mark_at h.right hq hs.mem₃ (by simp) (by simp)) hs.mem₂
      exact (h.impossible hs ht hw hyt (Or.inr hpw) (Or.inr (Or.inl hqw))).elim

include h in
theorem orient (hs : Star3 H v x y p r q s) :
    ∃ a b, Star3 H v x y q s a b ∧ a ∈ verts A ∧ b ∈ verts B := by
  rcases h.cross_first hs with ⟨hp,hr⟩|⟨hr,hp⟩
  · exact ⟨p,r,star3_of_edges h.dv hs.mem₁ hs.mem₃ hs.mem₂ hs.ne₁₃ hs.ne₁₂ hs.ne₂₃.symm,hp,hr⟩
  have hh : ({v,r,p} : Finset α) = {v,p,r} := by rw [Finset.pair_comm r p]
  refine ⟨r,p,star3_of_edges h.dv hs.mem₁ hs.mem₃ ?_ hs.ne₁₃ ?_ ?_,hr,hp⟩
  · rw [hh]; exact hs.mem₂
  · rw [hh]; exact hs.ne₁₂
  · rw [hh]; exact hs.ne₂₃.symm

include h in
theorem extract (hs : Star3 H v x y p r q s) :
    ∃ p q r s, CrossCase H x v y A B p q r s := by
  obtain ⟨p',r',hs',hp,hr⟩ := h.orient hs
  obtain ⟨q',s',ht,hq,hS⟩ := h.orient hs'
  have hd := disjoint_verts_of_comps h.left h.right h.ne
  refine ⟨p',q',r',s',ht,h.ne,h.eq,h.left,h.right,h.yA,hp,hq,hr,hS,?_,?_,?_,?_,?_,?_⟩
  · rintro T hT ⟨hy,hp'⟩
    obtain ⟨W,hW,hs'⟩ := h.available _ h.right _ hS
    exact h.impossible ht hT hW hy (Or.inl (Or.inl hp')) (Or.inr (Or.inr hs'))
  · rintro T hT ⟨hy,hq'⟩
    obtain ⟨W,hW,hr'⟩ := h.available _ h.right _ hr
    exact h.impossible ht hT hW hy (Or.inr (Or.inr hr')) (Or.inl (Or.inl hq'))
  · rintro W hW ⟨hr',hs'⟩
    obtain ⟨T,hT,hy⟩ := h.available _ h.left _ h.yA
    exact h.impossible ht hT hW hy (Or.inr (Or.inr hr')) (Or.inr (Or.inr hs'))
  · intro t hta
    have htF := verts_mono (isClosedIn_of_mem_comps h.left).1 hta
    have nr : t ≠ r' := fun e => Finset.disjoint_left.mp hd hta (e.symm ▸ hr)
    have ns : t ≠ s' := fun e => Finset.disjoint_left.mp hd hta (e.symm ▸ hS)
    rw [marked h.ha ht h.dx t htF]
    tauto
  · intro t htb
    have htF := verts_mono (isClosedIn_of_mem_comps h.right).1 htb
    have ny : t ≠ y := fun e => Finset.disjoint_left.mp hd (e.symm ▸ h.yA) htb
    have np : t ≠ p' := fun e => Finset.disjoint_left.mp hd (e.symm ▸ hp) htb
    have nq : t ≠ q' := fun e => Finset.disjoint_left.mp hd (e.symm ▸ hq) htb
    rw [marked h.ha ht h.dx t htF]
    tauto
  · rw [component_deg h.left h.yA]
    exact incident_deg h.ha ht.mem₁ (by simp) (by simp) (triple_ne h.ha.1 ht.mem₁).2.1
end Dual
end PA757.Cross
