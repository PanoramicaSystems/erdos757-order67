import Change
/- Returning the new leaf to its old position sends incidences back
   injectively on triples. Every old packing still works.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi.Change
variable {R L : sys} {I T e f : link} {i j p q x y z : ℝ} {b : ℝ → ℕ}

noncomputable def back (p q x : ℝ) := if x = q then p else x
noncomputable def reverse (i j p q : ℝ) (e : link) := if e = {i,j,q} then ({i,j,p}:link) else e
theorem preimage (h : x ≠ p) (e : back p q y = x) : y = x := by
  unfold back at e
  split at e
  · exact (h e.symm).elim
  exact e

variable (h : Change R L I i j p q b)
include h

theorem fixed (hx : x ∈ verts R) : back p q x = x :=
  by unfold back; rw [ite_eq_right (show x ≠ q from fun hh => h.fresh (hh ▸ hx))]

theorem image (he : e ∈ L) :
    reverse i j p q e ∈ R ∧ ∀ x ∈ e, back p q x ∈ reverse i j p q e := by
  unfold reverse
  split
  next eq =>
    refine ⟨h.old,?_⟩
    intro x hx
    rw [eq] at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · rw [h.fixed (h.residue.sub h.left)]
      simp
    · rw [h.fixed (h.residue.sub h.right)]
      simp
    · simp [back]
  next hn =>
    have he' := Finset.mem_of_mem_erase (h.fromR he hn)
    refine ⟨he',?_⟩
    intro x hx
    rwa [h.fixed (mem_verts_of_mem he' hx)]

theorem injective (he : e ∈ L) (hf : f ∈ L)
    (eq : reverse i j p q e = reverse i j p q f) : e = f := by
  have h1 : e ≠ {i,j,q} → e ≠ {i,j,p} := fun ne => (Finset.mem_erase.mp (h.fromR he ne)).1
  have h2 : f ≠ {i,j,q} → f ≠ {i,j,p} := fun ne => (Finset.mem_erase.mp (h.fromR hf ne)).1
  unfold reverse at eq
  split at eq <;> split at eq <;> grind

theorem share (s : Share L x z) : Share R (back p q x) (back p q z) := by
  obtain ⟨e,he,hx,hz⟩ := s
  obtain ⟨hf,t⟩ := h.image he
  exact ⟨_,hf,t x hx,t z hz⟩

theorem degree (hx : x ∈ verts R) : deg L x ≤ deg R x := by
  apply Finset.card_le_card_of_injOn (reverse i j p q)
  · intro e he
    obtain ⟨he,hx'⟩ := Finset.mem_filter.mp he
    obtain ⟨hf,m⟩ := h.image he
    exact Finset.mem_filter.mpr ⟨hf,h.fixed hx ▸ m _ hx'⟩
  · intro e he f hf
    exact h.injective (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1

theorem degree_old : deg L p + 1 = deg R p := by
  obtain ⟨ij,ip,jp⟩ := h.ne
  rw [h.eq,deg_insert_fresh h.new,ite_eq_right (by simp [ip.symm,jp.symm,h.different])]
  have := deg_erase_add_one h.old (show p ∈ _ by simp)
  omega

theorem eligible (hx : Eligible R x) : Eligible L x := by
  by_cases hp : x = p
  · subst x
    have := h.degree_old
    have := hx.low
    have := one_le_deg (h.kept hx.mem)
    exact Eligible.leaf (by omega)
  refine ⟨h.kept hx.mem,(h.degree hx.mem).trans hx.low,?_⟩
  intro e he f hf ef hxe hxf a ha an b hb bn z az bz
  obtain ⟨he',s⟩ := h.image he
  obtain ⟨hf',t⟩ := h.image hf
  have heq := h.fixed hx.mem
  have ne : reverse i j p q e ≠ reverse i j p q f := fun eq => ef (h.injective he hf eq)
  have r := hx.opp _ he' _ hf' ne (heq ▸ s x hxe) (heq ▸ t x hxf)
    _ (s a ha) (fun eq => an (preimage hp eq))
    _ (t b hb) (fun eq => bn (preimage hp eq)) _ (h.share az) (h.share bz)
  exact preimage hp r

theorem packed (pT : Pack R T) : Pack L T := by
  refine ⟨fun _ hx => h.eligible (pT.yes _ hx),?_⟩
  intro x hx y hy z xz yz
  exact pT.apart _ hx _ hy _ (h.fixed (pT.sub hx) ▸ h.share xz) (h.fixed (pT.sub hy) ▸ h.share yz)

theorem no_loss : J R ≤ J L := by
  obtain ⟨T,ht,eq⟩ := best R
  exact eq ▸ (h.packed ht).le

theorem cost_bound : cost L (pins (insert p I)) ≤
    cost R b - 495 + 45*((I.card:ℤ)-3) := by
  unfold cost
  rw [h.verts_eq,Finset.card_insert_of_notMem h.fresh,h.card,h.tau_eq,h.weight_eq,h.residue.w]
  have := h.no_loss
  omega
#print axioms cost_bound
end PA757.Review.Psi.Change
