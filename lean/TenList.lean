import TenStar
import TenTriangle
import TenSingles
/- The two complete classifications for order 10.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

theorem ten_base (a : InA H) (d : Subcubic H) (c : CutFree H) (v : Vector H 10 7 4) :
    Shown baseTens H := by
  have s : Instance H 10 7 4 := ⟨a,c,v.verts.ge,v.edges.symm,v.cover.ge,by rw [v.edges];decide⟩
  obtain ⟨x,dx,hx⟩ := ten_cubic a d v
  obtain ⟨G,alt,f,cc⟩ := hx.base
  have hv : x ∈ verts H := mem_verts_of_deg_pos (by rw [dx];decide)
  have u : Shown (augment 9 3 G) H := lifts a dx hv v.verts cc
  rcases alt with rfl | rfl
  · exact certify.sound s star_verified u
  exact certify.sound s triangle_verified u

theorem ten_four (a : Admissible H) (b : slack H = 0) (c : CutFree H)
    (v : Vector H 10 7 4) (dx : deg H x = 4) : Model ten4 H := by
  have s : Instance H 10 7 4 := ⟨a.ha,c,v.verts.ge,v.edges.symm,v.cover.ge,by rw [v.edges];decide⟩
  obtain ⟨f,cc⟩ := ten_high a b v.verts v.edges dx
  have hv : x ∈ verts H := mem_verts_of_deg_pos (by rw [dx];decide)
  have u : Shown (augment 9 4 singlesGrid) H := lifts a.ha dx hv v.verts cc
  obtain ⟨G,hg,m⟩ := certify.sound s singles_verified u
  have e : G = ten4 := by simpa [highTen] using hg
  exact e ▸ m

theorem ten_cplus (a : Admissible H) (c : Connected H) (b : slack H = 0)
    (n : (verts H).card = 10) :
    Vector H 10 7 4 ∧ Shown (ten4 :: baseTens) H := by
  have cf := cut_free a.ha a.hs (by omega) c
  have m := a.hs (verts H) (by omega)
  rw [Finset.filter_true_of_mem (fun e he => edge_subset_verts he)] at m
  have pos := c.1.card_pos
  have v : Vector H 10 7 4 := ⟨n,by unfold slack at b;omega,by unfold slack at b;omega⟩
  refine ⟨v,?_⟩
  by_cases sub : Subcubic H
  · obtain ⟨G,hg,u⟩ := ten_base a.ha sub cf v
    exact ⟨G,List.mem_cons_of_mem _ hg,u⟩
  obtain ⟨x,dx⟩ := high_of_not_subcubic a (by omega) sub
  exact ⟨_,List.mem_cons_self ..,ten_four a b cf v dx⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem omitted_control : certify 10 7 4 baseTens (augment 9 3 starGrid) starProof.tail = false := by
  decide +kernel

#print axioms ten_base
#print axioms ten_cplus
#print axioms omitted_control
end PA757.Review.Tables
