module

public import FourModel
public import FourStar

/-!
Pan Arabica Systems, private, 12 December 2026.
Obstructions to inserting a triple among four independent marks.
-/
@[expose] public section
open E757
namespace PA757.Four
variable {α : Type*} [DecidableEq α] {H : System α} {I : Finset α}
    {i j k l a b c d e f x y z u v w : α}

theorem Paint.Witness.reorder {G : Paint α α} (r : G.Witness u v w)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (eq : ({i,j,k} : Finset α) = {u,v,w}) : G.Witness i j k := by
  have hi : i ∈ ({u,v,w} : Finset α) := by rw [←eq]; simp
  have hj : j ∈ ({u,v,w} : Finset α) := by rw [←eq]; simp
  have hk : k ∈ ({u,v,w} : Finset α) := by rw [←eq]; simp
  have r₁ := r.swap
  have r₂ := r.flip
  have r₃ := r₁.flip
  have r₄ := r₂.swap
  have r₅ := r₄.flip
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj hk
  rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj <;>
    rcases hk with hk|hk|hk <;> subst i j k <;> first | assumption | contradiction

namespace Marks
variable (g : Marks H I)
include g

private theorem spoke
    (h : ({i,j,k} : Finset α) ⊆ I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (eq : ({i,j,k} : Finset α) = {u,v,w})
    (h₁ : ({u,a,b} : Finset α) ∈ H) (h₂ : ({u,c,d} : Finset α) ∈ H)
    (h₃ : ({v,a,c} : Finset α) ∈ H) (h₄ : ({w,b,d} : Finset α) ∈ H) :
    g.graph.Witness i j k := by
  rw [eq] at h
  have hu : u ∈ I := h (by simp)
  have hv : v ∈ I := h (by simp)
  have hw : w ∈ I := h (by simp)
  exact Paint.Witness.reorder
    (.inr (.inl ⟨_,_,_,_,⟨hu,h₁⟩,⟨hu,h₂⟩,⟨hv,h₃⟩,⟨hw,h₄⟩⟩)) ij ik jk eq

private theorem side
    (h : ({i,j,k} : Finset α) ⊆ I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (eq : ({i,j,k} : Finset α) = {u,v,w})
    (h₁ : ({x,u,a} : Finset α) ∈ H) (h₂ : ({x,v,b} : Finset α) ∈ H)
    (h₃ : ({x,w,c} : Finset α) ∈ H) (h₄ : ({a,b,c} : Finset α) ∈ H) :
    g.graph.Witness i j k := by
  rw [eq] at h
  have hu : u ∈ I := h (by simp)
  have hv : v ∈ I := h (by simp)
  have hw : w ∈ I := h (by simp)
  exact Paint.Witness.reorder
    (.inl ⟨_,_,_,_,⟨hu,t12 h₁⟩,⟨hv,t12 h₂⟩,⟨hw,t12 h₃⟩,
      g.outside ⟨hu,t23 (t12 h₁)⟩,g.outside ⟨hv,t23 (t12 h₂)⟩,
      g.outside ⟨hw,t23 (t12 h₃)⟩,h₄⟩) ij ik jk eq

theorem witness (hf : F7Free H)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (bad : ¬ F7Free (insert {i,j,k} H)) : g.graph.Witness i j k := by
  obtain ⟨r, hr, hs⟩ := exists_copy_of_not_F7Free bad
  have hit : ({i,j,k} : Finset α) ∈ f7edges r := by
    by_contra hn
    apply not_subset_of_F7Free hf hr
    intro e he
    exact (Finset.mem_insert.mp (hs he)).resolve_left (fun eq => hn (eq ▸ he))
  have old : ∀ {e}, e ∈ f7edges r → ∀ t : Fin 7, r t ∈ e →
      r t ∉ ({i,j,k} : Finset α) → e ∈ H := by
    intro e he t ht hn
    exact (Finset.mem_insert.mp (hs he)).resolve_left (fun eq => hn (eq ▸ ht))
  have h : ({i,j,k} : Finset α) ⊆ I :=
    Finset.insert_subset_iff.mpr ⟨hi,Finset.insert_subset_iff.mpr
      ⟨hj,Finset.singleton_subset_iff.mpr hk⟩⟩
  simp only [f7edges,Finset.mem_insert,Finset.mem_singleton] at hit
  rcases hit with t|t|t|t|t
  · refine g.spoke (a := r 3) (b := r 4) (c := r 5) (d := r 6) h ij ik jk t ?_ ?_ ?_ ?_
    · exact old (by simp [f7edges]) 3 (by simp) (by simp [t,hr.eq_iff])
    · exact old (by simp [f7edges]) 5 (by simp) (by simp [t,hr.eq_iff])
    · exact old (by simp [f7edges]) 5 (by simp) (by simp [t,hr.eq_iff])
    · exact old (by simp [f7edges]) 4 (by simp) (by simp [t,hr.eq_iff])
  · refine g.spoke (a := r 1) (b := r 2) (c := r 5) (d := r 6) h ij ik jk t ?_ ?_ ?_ ?_
    · exact old (by simp [f7edges]) 1 (by simp) (by simp [t,hr.eq_iff])
    · exact old (by simp [f7edges]) 5 (by simp) (by simp [t,hr.eq_iff])
    · apply t12; exact old (by simp [f7edges]) 5 (by simp) (by simp [t,hr.eq_iff])
    · apply t12; exact old (by simp [f7edges]) 6 (by simp) (by simp [t,hr.eq_iff])
  · refine g.spoke (a := r 1) (b := r 2) (c := r 3) (d := r 4) h ij ik jk t ?_ ?_ ?_ ?_
    · exact old (by simp [f7edges]) 1 (by simp) (by simp [t,hr.eq_iff])
    · exact old (by simp [f7edges]) 3 (by simp) (by simp [t,hr.eq_iff])
    · apply t31; exact old (by simp [f7edges]) 1 (by simp) (by simp [t,hr.eq_iff])
    · apply t31; exact old (by simp [f7edges]) 2 (by simp) (by simp [t,hr.eq_iff])
  · refine g.side (x := r 0) (a := r 2) (b := r 4) (c := r 6) h ij ik jk t ?_ ?_ ?_ ?_
    · exact old (by simp [f7edges]) 0 (by simp) (by simp [t,hr.eq_iff])
    · exact old (by simp [f7edges]) 0 (by simp) (by simp [t,hr.eq_iff])
    · exact old (by simp [f7edges]) 0 (by simp) (by simp [t,hr.eq_iff])
    · exact old (by simp [f7edges]) 2 (by simp) (by simp [t,hr.eq_iff])
  · refine g.side (x := r 0) (a := r 1) (b := r 3) (c := r 5) h ij ik jk t ?_ ?_ ?_ ?_
    · apply t23; exact old (by simp [f7edges]) 0 (by simp) (by simp [t,hr.eq_iff])
    · apply t23; exact old (by simp [f7edges]) 0 (by simp) (by simp [t,hr.eq_iff])
    · apply t23; exact old (by simp [f7edges]) 0 (by simp) (by simp [t,hr.eq_iff])
    · exact old (by simp [f7edges]) 1 (by simp) (by simp [t,hr.eq_iff])

/-- If inserting any three marks creates a forbidden copy, their coloured links
    must have the eight-edge bipartite form. -/
theorem block (hf : F7Free H) (card : I.card = 4)
    (bad : ∀ {i j k}, i ∈ I → j ∈ I → k ∈ I → i ≠ j → i ≠ k → j ≠ k →
      ¬ F7Free (insert {i,j,k} H)) :
    g.graph.Block (fun p => p ∈ I) := by
  obtain ⟨i,j,k,l,ij,ik,il,jk,jl,kl,eq⟩ := Finset.card_eq_four.mp card
  refine Paint.forced ?_ (show D4 i j k l from ⟨ij,ik,il,jk,jl,kl⟩)
    (by simp [eq]) (by simp [eq]) (by simp [eq]) (by simp [eq])
  intro x y z hx hy hz xy xz yz
  exact g.witness hf hx hy hz xy xz yz (bad hx hy hz xy xz yz)

end Marks
end PA757.Four
