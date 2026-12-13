import AvoidCover
/- Restoring a minimum on the old system through an unavailable point.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

theorem cut_added (he : Prior M) (l : Light M (M+1)) (a : Allowed (insert e R))
    (s : Sufficient (insert e R) m) (n : (insert e R).card < M)
    (v : cost (insert e R) m ≤ 69) (z0 : z ∈ e) (mz : 0 < m z)
    (cold : ∀ x, 0 < m x → x ∉ e → ¬ Available R x)
    (drop : tau (insert e R) = tau R + 1) : CutFree (insert e R) := by
  by_contra nt
  obtain ⟨F,sp⟩ := he.splits a s n (by omega)
  have pc := split_pieces he l a sp n.le (fun _ => n) (by omega) (by omega)
  have ra := a.mono (Finset.subset_insert e R)
  have ef : e ∈ F := by
    by_contra no
    have sub : F ⊆ R := fun f hf => (Finset.mem_insert.mp (sp.sub hf)).resolve_left
      (fun eq => no (eq ▸ hf))
    have := sp.tau_eq
    have := tau_mono ra.inA.edges_nonempty sub
    omega
  have h : e ∈ (comps F).biUnion id := by rw [biUnion_comps pc.a.inA.edges_nonempty];exact ef
  obtain ⟨C,hc,ec⟩ := Finset.mem_biUnion.mp h
  change e ∈ C at ec
  obtain ⟨x,hx,mx,out⟩ := sp.separates nt C hc
  obtain ⟨W,hw,hD⟩ := avoid_cover a.inA sp pc v hc (mem_verts_of_mem ec z0) mz hx mx out
  obtain ⟨T,ht,_⟩ := exists_tauSet ra.inA.edges_nonempty
  have cut := isClosedIn_of_mem_comps hc
  have small : W.card ≤ (T \ verts C).card := by
    rw [hw.2]
    apply tau_le_card
    intro f hf
    obtain ⟨hf,no⟩ := Finset.mem_sdiff.mp hf
    have fr := (Finset.mem_insert.mp (sp.sub hf)).resolve_left (fun eq => no (eq.symm ▸ ec))
    obtain ⟨i,hi⟩ := ht.1 f fr
    obtain ⟨fi,ti⟩ := Finset.mem_inter.mp hi
    exact ⟨i,Finset.mem_inter.mpr ⟨fi,Finset.mem_sdiff.mpr ⟨ti,Finset.disjoint_right.mp
      (closed_complement_disjoint cut) (mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨hf,no⟩) fi)⟩⟩⟩
  let Z := (T ∩ verts C) ∪ W
  have ok : IsTransversal R Z := by
    intro f hf
    by_cases fc : f ∈ C
    · obtain ⟨i,hi⟩ := ht.1 f hf
      obtain ⟨if',it⟩ := Finset.mem_inter.mp hi
      exact ⟨i,Finset.mem_inter.mpr ⟨if',Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨it,mem_verts_of_mem fc if'⟩)⟩⟩
    have g : (f ∩ W).Nonempty := by
      by_cases ff : f ∈ F
      · exact hw.1 _ (Finset.mem_sdiff.mpr ⟨ff,fc⟩)
      exact hD _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hf,ff⟩))
    obtain ⟨i,hi⟩ := g
    obtain ⟨fi,wi⟩ := Finset.mem_inter.mp hi
    exact ⟨i,Finset.mem_inter.mpr ⟨fi,Finset.mem_union_right _ wi⟩⟩
  have sz : Z.card ≤ tau R := by
    have := Finset.card_sdiff_add_card_inter T (verts C)
    have := ht.2
    exact (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨y,hy⟩ := hD {x} (by simp)
  obtain ⟨yx,yw⟩ := Finset.mem_inter.mp hy
  exact cold x mx (fun xe => out (mem_verts_of_mem ec xe))
    ⟨Z,⟨ok,le_antisymm sz (tau_le_card ok)⟩,Finset.mem_union_right _ (Finset.mem_singleton.mp yx ▸ yw)⟩

#print axioms cut_added
end PA757.Review.Psi
