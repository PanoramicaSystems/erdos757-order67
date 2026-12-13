import Neighbour
/- Reversing a failed point-plus-pair prescription at value through 102.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

def MidRow (H : sys) :=
  (Vector H 8 5 3 ∧ 86 ≤ val H) ∨
  (Vector H 20 15 8 ∧ 93 ≤ val H) ∨
  (Vector H 32 25 13 ∧ 98 ≤ val H)

def ForkRow (H : sys) :=
  (Vector H 8 5 3 ∧ 86 ≤ val H) ∨
  (Vector H 20 15 8 ∧ 97 ≤ val H) ∨
  (Vector H 32 25 13 ∧ 98 ≤ val H)

theorem MidRow.min (h : MidRow H) : 86 ≤ val H := by unfold MidRow at h; omega
theorem ForkRow.mid (h : ForkRow H) : MidRow H := by
  rcases h with h|⟨r,v⟩|h
  · exact .inl h
  · exact .inr (.inl ⟨r,by omega⟩)
  exact .inr (.inr h)

theorem GrowResult.rev {w : ℝ} (r : GrowResult H z p q y w) :
    del (twoEdge H z p q y w) {y} = H ∧ deg (twoEdge H z p q y w) y = 2 ∧
      Share (twoEdge H z p q y w) w y := by
  have eq : del (twoEdge H z p q y w) {y} = H := by
    ext e
    simp only [del,Finset.mem_filter,twoEdge,Finset.mem_insert,Finset.disjoint_singleton_right]
    constructor
    · rintro ⟨(rfl|rfl|h),hn⟩
      · exact (hn (by simp)).elim
      · exact (hn (by simp)).elim
      exact h
    intro h
    exact ⟨.inr (.inr h),fun he => r.fresh (mem_verts_of_mem h he)⟩
  have hm := card_eq_card_del_add_deg (twoEdge H z p q y w) y
  rw [eq,r.card] at hm
  exact ⟨eq,by omega,{y,z,w},Finset.mem_insert_self _ _,by simp,by simp⟩

theorem Prior.fork_row (he : Prior M) (i : LocalInput) (a : Allowed H) (c : CutFree H)
    (m : H.card + 2 ≤ M) (v : val H ≤ 102) (hf : Fork H z p q) : ForkRow H := by
  obtain ⟨y,w,r⟩ := fork_result hf a c.connected
  have := r.bound
  have hc := r.free c
  have row := he.table i r.allowed hc (by rw [r.card];omega)
    (by omega) (.inl ⟨w,r.leaf⟩)
  have sz := congrArg Finset.card r.vertices
  rw [Finset.card_insert_of_notMem r.fresh',Finset.card_insert_of_notMem r.fresh] at sz
  have := r.tau_eq
  have := r.card
  rcases row.three (by omega) with h|h|h
  · obtain ⟨n,m,t⟩ := h.1
    have := J_nbd_three a.inA
    exact .inl ⟨⟨by omega,by omega,by omega⟩,by rw [val_eq]; omega⟩
  · obtain ⟨eq,dy,sh⟩ := r.rev
    have j := i.corner _ r.allowed hc h.1 (he.below (by omega)) _ _ sh r.leaf dy
    rw [eq] at j
    obtain ⟨n,m,t⟩ := h.1
    exact .inr (.inl ⟨⟨by omega,by omega,by omega⟩,by rw [val_eq]; omega⟩)
  have := h.min
  obtain ⟨n,m,t⟩ := h.1
  exact .inr (.inr ⟨⟨by omega,by omega,by omega⟩,by omega⟩)

structure MediumBase (H : sys) (M : ℕ) : Prop where
  a : Allowed H
  c : CutFree H
  m : H.card + 5 ≤ M
  v : val H ≤ 102

structure Regular (H : sys) (M : ℕ) : Prop extends MediumBase H M where
  clean : ¬ MidRow H

namespace Regular
variable (h : Regular H M)
include h

theorem simple (he : Prior M) (i : LocalInput) (hf : Fork H z p q) : False :=
  h.clean (he.fork_row i h.a h.c (by have := h.m;omega) h.v hf).mid

theorem avail (he : Prior M) : AllAvail H :=
  he.all_free h.a h.c (by have := h.m;omega) (by have := h.v;omega)

theorem adjacent (he : Prior M) (i : LocalInput)
    (hz : z ∈ verts H) (hp : p ∈ verts H) (hq : q ∈ verts H)
    (dz : deg H z ≤ 2) (dp : deg H p ≤ 2) (dq : deg H q ≤ 2)
    (pq : p ≠ q) (ip : Incomp H z p) (iq : Incomp H z q) :
    Share H p q := by
  by_contra no
  have av := h.avail he z hz
  apply h.simple he i (z:=z) (p:=p) (q:=q)
  refine ⟨hz,hp,hq,dz,dp,dq,av.ne_of_incomp ip,av.ne_of_incomp iq,pq,?_,ip,iq⟩
  intro hd
  obtain ⟨_,e,he,hp,hq⟩ := adj_iff_incident.mp hd
  exact no ⟨e,he,hp,hq⟩
end Regular

#print axioms Prior.fork_row
end PA757.Review.Psi
