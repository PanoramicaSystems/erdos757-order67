import Return22
import GridAct
import Grid22All
/- The finite local duties, with every 22-point classification step proved under Prior 17.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

theorem Stage.coverage (t : Stage K) (k : LowKind K) :
    Shown crossList K ∨ Shown swapList K := by
  have he := t.he
  have v := t.score
  have m := t.vec.edges
  have ak := t.a
  have c := t.c
  by_cases leaf : ∃ u, deg K u = 1
  · obtain ⟨u,du⟩ := leaf
    obtain ⟨x,y,edge,ux,uy,xy⟩ := leaf_triple ak.inA du
    have hu : u ∈ ({u,x,y}:link) := by simp
    have alt : ∀ w ∈ ({u,x,y}:link), u ≠ w → deg K w = 2 ∨ Shown crossList K := by
      intro w hw ne
      have hv := mem_verts_of_mem edge hw
      have := one_le_deg hv
      have h1 : deg K w ≠ 1 := by
        intro dw
        rw [c.double_leaf ak.inA edge hu hw ne du dw,Finset.card_singleton] at m
        omega
      have := ak.subcubic w
      by_cases d : deg K w = 2
      · exact Or.inl d
      exact .inr (t.direct (mem_verts_of_mem edge hu) hv (leaf_incomp du edge hu hw ne) (by omega))
    rcases alt x (by simp) ux with dx|u
    · rcases alt y (by simp) uy with dy|w
      · obtain ⟨i,a,j,b,ct⟩ := trim_cut he ak c m.le (by omega) edge du dx dy
        have h := (he.light ten_leaf 18).shed he ak c m.le (by omega) (by omega) ct (by simp) du
        exact .inr (t.rebuild h ct (trim_ends ak.inA ct h.gone))
      exact .inl w
    exact .inl u
  obtain ⟨x,hx,y,hy,dx,dy,ip⟩ := k.resolve_left leaf
  push Not at leaf
  have := leaf x
  have := leaf y
  have := one_le_deg hx
  have := one_le_deg hy
  exact .inl (t.direct hx hy ip (by omega))

theorem facts22 (ak : Allowed K) (c : CutFree K) (v : Vector K 22 17 9)
    (k : LowKind K) (he : Prior K.card) : Facts K 22 := by
  have t : Stage K := ⟨by rwa [← v.edges],ak,c,v⟩
  have s : Instance K 22 17 9 := ⟨ak.inA,c,v.verts.ge,v.edges.symm,v.cover.ge,
    by rw [v.edges];decide⟩
  have h : Shown cell22_Rows K := by
    rcases t.coverage k with h|h
    · exact cubicTest.sound s ak.subcubic cross_verified h
    exact cubicTest.sound s ak.subcubic swap_verified h
  obtain ⟨G,hg,h⟩ := h
  exact cell22_done hg _ v h

theorem focused (ak : Allowed K) (c : CutFree K) (h : Focused K) :
    ∃ n, n ≠ 17 ∧ Facts K n := by
  rcases h with v|⟨v,k,he⟩
  · exact ⟨10,by decide,ten_facts ak c v⟩
  exact ⟨22,by decide,facts22 ak c v k he⟩

theorem local_checked : LocalInput := by
  constructor
  · intro H a c v
    obtain ⟨n,ne,h⟩ := focused a c v
    exact h.leaf ne
  · intro H a c v
    obtain ⟨n,ne,h⟩ := focused a c v
    exact h.hit ne a.subcubic
  · intro H a c v
    obtain ⟨n,ne,h⟩ := focused a c v
    exact h.close ne
  · intro H a c v
    exact (ten_facts a c v).ten rfl
  intro H a c v he x y sh dx dy
  exact (facts22 a c v (.inl ⟨x,dx⟩) he).corner rfl x y sh dx dy

theorem psi_checked : SubcubicInput := no_challenge.subcubic local_checked

#print axioms Stage.coverage
#print axioms local_checked
#print axioms psi_checked
end PA757.Review.Tables
