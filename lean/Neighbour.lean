import LowTable
/- Closed neighbourhoods in a linear system and packing estimates.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

open scoped Classical in
noncomputable def nbd (H : sys) (x : ℝ) := (verts H).filter (Share H x)

@[simp] theorem mem_nbd : y ∈ nbd H x ↔ Share H x y := by
  simp only [nbd,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨h.symm.mem,h⟩⟩

theorem nbd_sub : nbd H x ⊆ verts H := fun _ hh => (mem_nbd.mp hh).symm.mem

theorem nbd_size (a : InA H) (hx : x ∈ verts H) :
    (nbd H x).card = 2*deg H x + 1 := by
  let F := H.filter (x ∈ ·)
  let Y := F.biUnion (fun e => e.erase x)
  have hy : x ∉ Y := by
    intro h
    obtain ⟨e,_,hx⟩ := Finset.mem_biUnion.mp h
    exact Finset.notMem_erase _ _ hx
  have eq : nbd H x = insert x Y := by
    ext y
    rw [mem_nbd,Finset.mem_insert]
    constructor
    · rintro ⟨e,he,hx,hy⟩
      by_cases h : y = x
      · exact .inl h
      exact .inr (Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hx⟩,
        Finset.mem_erase.mpr ⟨h,hy⟩⟩)
    rintro (rfl|h)
    · exact Share.self hx
    obtain ⟨e,he,hy⟩ := Finset.mem_biUnion.mp h
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    exact ⟨e,he,hx,(Finset.mem_erase.mp hy).2⟩
  have dis : (↑F : Set link).PairwiseDisjoint (fun e => e.erase x) := by
    intro e he f hf ne
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    obtain ⟨hf,hx'⟩ := Finset.mem_filter.mp hf
    apply Finset.disjoint_left.mpr
    intro z ez fz
    obtain ⟨nx,ze⟩ := Finset.mem_erase.mp ez
    exact nx (Finset.card_le_one.mp (a.1.linear e he f hf ne) z (Finset.mem_inter.mpr
      ⟨ze,(Finset.mem_erase.mp fz).2⟩) x (Finset.mem_inter.mpr ⟨hx,hx'⟩))
  have sz : ∀ e ∈ F, (e.erase x).card = 2 := by
    intro e he
    obtain ⟨h,hx⟩ := Finset.mem_filter.mp he
    rw [Finset.card_erase_of_mem hx,a.1.card3 _ h]
  rw [eq,Finset.card_insert_of_notMem hy,show Y = _ from rfl,Finset.card_biUnion dis,
    Finset.sum_congr rfl sz,Finset.sum_const,smul_eq_mul]
  change F.card * 2 + 1 = 2 * F.card + 1
  rw [Nat.mul_comm]

theorem Pack.nbd_sum (t : Pack H X) (a : InA H) :
    ∑ x ∈ X, (2*deg H x + 1) ≤ (verts H).card := by
  have dis : (↑X : Set ℝ).PairwiseDisjoint (nbd H) := by
    intro x hx y hy ne
    exact Finset.disjoint_left.mpr fun z hz h => ne (t.apart _ hx _ hy _
      (mem_nbd.mp hz) (mem_nbd.mp h))
  have h : X.biUnion (nbd H) ⊆ verts H := by
    intro z hz
    obtain ⟨x,_,h⟩ := Finset.mem_biUnion.mp hz
    exact nbd_sub h
  have hs := Finset.card_le_card h
  rw [Finset.card_biUnion dis,Finset.sum_congr rfl (fun _ hx => nbd_size a (t.sub hx))] at hs
  exact hs

theorem J_nbd (a : InA H) {k : ℕ} (low : ∀ x ∈ verts H, k ≤ deg H x) :
    (2*k+1)*J H ≤ (verts H).card := by
  obtain ⟨X,t,eq⟩ := best H
  have h := (Finset.sum_le_sum (s:=X) (f:=fun _ => 2*k+1)
    (g:=fun x => 2*deg H x+1) (fun _ hx => by have := low _ (t.sub hx);omega)).trans (t.nbd_sum a)
  rwa [Finset.sum_const,smul_eq_mul,eq,Nat.mul_comm] at h

theorem J_nbd_three (a : InA H) : 3*J H ≤ (verts H).card :=
  J_nbd (k:=1) a (fun _ h => one_le_deg h)

theorem J_nbd_five (a : InA H) (nl : ∀ x, deg H x ≠ 1) : 5*J H ≤ (verts H).card :=
  J_nbd (k:=2) a (fun x h => by have := one_le_deg h; have := nl x;omega)

theorem Eligible.neighbour (h : Eligible H x) (a : InA H) (he : e ∈ H) (hf : f ∈ H)
    (ne : e ≠ f) (xe : x ∈ e) (xf : x ∈ f) (ye : y ∈ e) (yx : y ≠ x)
    (zf : z ∈ f) (zx : z ≠ x) : 2*(deg H y + deg H z) + 1 ≤ (verts H).card := by
  have small : (nbd H y ∩ nbd H z).card ≤ 1 := by
    have hit : ∀ t ∈ nbd H y ∩ nbd H z, t = x := by
      intro t ht
      obtain ⟨ty,tz⟩ := Finset.mem_inter.mp ht
      exact h.opp e he f hf ne xe xf y ye yx z zf zx t (mem_nbd.mp ty) (mem_nbd.mp tz)
    exact Finset.card_le_one.mpr fun _ u _ v => (hit _ u).trans (hit _ v).symm
  have hh := Finset.card_union_add_card_inter (nbd H y) (nbd H z)
  rw [nbd_size a (mem_verts_of_mem he ye),nbd_size a (mem_verts_of_mem hf zf)] at hh
  have := Finset.card_le_card (Finset.union_subset (nbd_sub (H:=H) (x:=y)) (nbd_sub (x:=z)))
  omega

#print axioms Eligible.neighbour
end PA757.Review.Psi
