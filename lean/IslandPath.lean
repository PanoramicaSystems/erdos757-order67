import IslandIdentify
/- The seven triples of a directed path, with the new three-contact estimate.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

variable {v w : ℝ}

theorem seven_away (h : Challenge H M) (sub : A ⊂ H) (vA : val A ≤ 145)
    (rows : D ⊆ A) (ct : D.card = 7) (tr : IsTransversal D X) (xt : X.card ≤ 3)
    (gone : I ⊆ verts A) (ni : I.card = 7) (full : ∀ p ∈ I, deg A p ≤ deg D p)
    (sur : Y.card ≤ 3) (old : border H A ⊆ I) (inside : verts D ⊆ I ∪ Y) : False := by
  let T := A \ D
  have sa : T ⊆ A := Finset.sdiff_subset
  have eq : A \ T = D := by
    ext e
    simp only [T,Finset.mem_sdiff]
    exact ⟨fun k => Classical.byContradiction (fun n => k.2 ⟨k.1,n⟩),
      fun k => ⟨rows k,fun h => h.2 k⟩⟩
  have lost : I ⊆ verts A \ verts T := by
    intro z hz
    refine Finset.mem_sdiff.mpr ⟨gone hz,?_⟩
    intro zt
    have := one_le_deg zt
    have := full z hz
    have d := deg_split sa z
    rw [eq] at d
    omega
  have bound : border H T ⊆ Y := by
    intro z hz
    obtain ⟨zt,zh⟩ := Finset.mem_inter.mp hz
    have nz : z ∉ I := fun k => (Finset.mem_sdiff.mp (lost k)).2 zt
    obtain ⟨e,he,ze⟩ := in_verts_iff.mp zh
    obtain ⟨eh,et⟩ := Finset.mem_sdiff.mp he
    have ea : e ∈ A := by
      by_contra no
      exact nz (old (Finset.mem_inter.mpr ⟨verts_mono sa zt,
        mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨eh,no⟩) ze⟩))
    have ed : e ∈ D := by rw [← eq];exact Finset.mem_sdiff.mpr ⟨ea,et⟩
    exact (Finset.mem_union.mp (inside (mem_verts_of_mem ed ze))).resolve_left nz
  have cap := h.patch (Finset.ssubset_of_subset_of_ssubset sa sub) ((Finset.card_le_card bound).trans sur)
  have a := h.a.mono (sa.trans sub.1)
  obtain ⟨U,hu,_⟩ := exists_tauSet a.inA.edges_nonempty
  have cv := transversal_union hu.1 tr
  rw [show T ∪ D = A from Finset.sdiff_union_of_subset rows] at cv
  have t := (tau_le_card cv).trans (Finset.card_union_le _ _)
  rw [hu.2] at t
  have := J_loss sa
  have := Finset.card_le_card lost
  have := Finset.card_sdiff_add_card_eq_card (verts_mono sa)
  have m := Finset.card_sdiff_add_card_eq_card sa
  rw [eq] at m
  rw [val_eq] at cap vA
  omega

namespace Island
variable (r : Island H A M u v w)
include r
set_option maxHeartbeats 500000 in
theorem path (many : A.card ≠ 1) (du : deg A u = 1) (dv : deg A v = 1) (dw : deg A w = 1)
    (uv : Arrow A u v) (vw : Arrow A v w) : False := by
  have suv := r.separated many du dv
  have suw := r.back.separated many du dw
  have svw := r.front.back.separated many dv dw
  obtain ⟨x,a,y,z,s,l,t,k⟩ := uv.path vw r.a dv suv suw svw
  obtain ⟨n,inc,_⟩ := k.incidence (Finset.Subset.refl _) r.a du dv dw suv suw svw
  refine seven_away (X:={x,y,s}) (I:={u,x,v,y,w,s,t}) (Y:={a,z,l}) r.base r.sub r.cheap k.rows_sub n (SevenShape.rows_cover u v w x a y z s l t)
    Finset.card_le_three k.internal_sub (k.internal_card r.a suv suw svw) inc Finset.card_le_three
    ?_ (SevenShape.rows_points u v w x a y z s l t)
  rw [r.edge]
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> simp

theorem leaves (many : A.card ≠ 1) (du : deg A u = 1) (dv : deg A v = 1) (dw : deg A w = 1) :
    False := by
  have uv := r.arrow many du dv
  have uw := r.back.arrow many du dw
  have vw := r.front.back.arrow many dv dw
  rcases uv with uv|vu
  · rcases vw with vw|wv
    · exact r.path many du dv dw uv vw
    rcases uw with uw|wu
    · exact r.back.path many du dw dv uw wv
    exact r.back.front.path many dw du dv wu uv
  rcases uw with uw|wu
  · exact r.front.path many dv du dw vu uw
  rcases vw with vw|wv
  · exact r.front.back.path many dv dw du vw wu
  exact r.front.back.front.path many dw dv du wv vu

end Island
#print axioms Island.leaves
end PA757.Review.Psi
