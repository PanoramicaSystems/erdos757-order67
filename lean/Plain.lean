import NoThird
/- All-low edge incident with a cubic point via an adjacent edge. Adapted from FourCandidate.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

open PA757.Cycles

theorem Challenge.separateLeaves (h : Challenge H M) : SeparateLeaves H := by
  intro x hx e f he hf a b ha hb hab da db
  have hd := h.peel hx
  have hef : e ≠ f := by
    intro eq
    subst f
    have one := hd.free.double_leaf hd.allowed.inA he ha hb hab da db
    have n := hd.verts_eq
    have three := hd.allowed.inA.1.card3 e he
    rw [one,verts_singleton,three] at n
    have := h.large
    omega
  have := h.m
  have := hd.size
  exact h.light.separated h.prior hd.allowed hd.free (by omega) (by omega)
    (h.cubic_delete hx).2 he hf hef ha hb da db

structure Plain (H : sys) (M : ℕ) (x u v w : ℝ) : Prop where
  min : Challenge H M
  base : ({u,v,w} : link) ∈ H
  du : deg H u = 2
  dv : deg H v = 2
  dw : deg H w = 2
  dx : deg H x = 3
  adj : (adjGraph H).Adj x u

theorem find_plain (h : Challenge H M)
    (hn : ¬ No222 H) : ∃ x u v w, Plain H M x u v w := by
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
    have heq := h.c.connected.eq_of_closed hc hf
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
  obtain ⟨v,w,-,-,-,heq⟩ := exists_eq_triple (h.a.inA.1.card3 f (hs hf')) huf
  have hbase : ({u,v,w} : link) ∈ H := heq ▸ hs hf'
  have dv := two v (mem_verts_of_mem hf' (by simp [heq]))
  have dw := two w (mem_verts_of_mem hf' (by simp [heq]))
  have du := two u hu
  apply Finset.mem_filter.mpr
  refine ⟨he,?_⟩
  intro x hx
  have hx' := one_le_deg (mem_verts_of_mem he hx)
  have dx := h.a.subcubic x
  have nd := h.clear.1 x
  by_contra hn'
  have d : deg H x = 3 := by omega
  exact no ⟨x,u,v,w,h,hbase,du,dv,dw,d,inc he hx hue (unequal_deg d du)⟩

namespace Plain
variable (h : Plain H M x u v w)
include h

theorem base_kept : ({u,v,w} : link) ∈ del H {x} :=
  mem_del_of_not_mem h.base (by simp [unequal_deg h.dx h.du,
    unequal_deg h.dx h.dv,unequal_deg h.dx h.dw])

theorem du' : deg (del H {x}) u = 1 := by
  have ht := neighbor_loss h.min.a.inA.1 h.adj
  have := h.du
  omega

theorem corners {t : ℝ} (ht : t ∈ ({u,v,w} : link)) (ut : u ≠ t)
    (dt : deg H t = 2) : deg (del H {x}) t = 2 := by
  have hm := deg_mono (del_subset H {x}) t
  have hp := one_le_deg (mem_verts_of_mem h.base_kept ht)
  by_contra hn
  have hd : deg (del H {x}) t = 1 := by omega
  have hs := h.min.separateLeaves h.dx h.base_kept h.base_kept (by simp) ht ut h.du' hd
  exact Finset.disjoint_left.mp hs ht ht


theorem dv' : deg (del H {x}) v = 2 :=
  h.corners (by simp) (triple_ne h.min.a.inA.1 h.base).1 h.dv

theorem dw' : deg (del H {x}) w = 2 :=
  h.corners (by simp) (triple_ne h.min.a.inA.1 h.base).2.1 h.dw


theorem stems : Stems H (del H {x}) u v w M :=
  ⟨h.min.peel h.dx,h.base_kept,h.du',h.dv',h.dw'⟩

end Plain
#print axioms find_plain
#print axioms Plain.stems
end PA757.Review.Psi
