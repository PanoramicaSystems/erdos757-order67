module

public import FourMarks
public import MarkedComponents
public import FreshEdge

/-!
Pan Arabica Systems, private, 12 December 2026.
Mark once at each listed point. Inserting a triple on three separated unavailable
marks forces a forbidden configuration when the remaining potential is small.
-/

@[expose] public section
open E757
namespace PA757.Four

variable {α : Type*} [DecidableEq α] {H F : System α} {I J : Finset α}
    {i j k l a b c d e f x y z u v w : α} {M : ℕ}

def pins (I : Finset α) (x : α) : ℕ := if x ∈ I then 1 else 0

@[simp] theorem pins_pos : 0 < pins I x ↔ x ∈ I := by by_cases h : x ∈ I <;> simp [pins,h]
@[simp] theorem pins_zero : pins I x = 0 ↔ x ∉ I := by simp [pins]

theorem pins_card (H : System α) (I : Finset α) :
    weight H (pins I) = (verts H ∩ I).card := by
  unfold weight pins
  rw [← Finset.card_filter]
  congr 1

theorem remark_pins {d : α → ℕ} (hs : Sufficient H d)
    (h : ∀ x ∈ verts H, 0 < d x → x ∈ I) :
    Sufficient H (pins (verts H ∩ I)) := by
  refine ⟨fun x hx => by simp [hx], ?_⟩
  intro A ha hn
  apply (hs.2 A ha hn).trans
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxa,hx⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxa,hx.imp_left (fun hp =>
    pins_pos.mpr (Finset.mem_inter.mpr
      ⟨verts_mono ha hxa,h x (verts_mono ha hxa) hp⟩))⟩

/-- Premises on the four unavailable marks after removing a leaf support. -/
structure Residue (H : System α) (I : Finset α) (M : ℕ) : Prop where
  earlier : Earlier α M
  allowed : Allowed H
  size : H.card + 6 ≤ M
  connected : Connected H
  potential : U H ≤ 24
  card : I.card = 4
  sub : I ⊆ verts H
  sufficient : Sufficient H (pins I)
  low : ∀ x ∈ I, deg H x ≤ 2
  cold : ∀ x ∈ I, ¬ Available H x

namespace Residue
variable (r : Residue H I M) (g : Marks H I)
include r

private theorem inserted {s : Finset α}
    (hs : s ⊆ I) (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Sufficient (insert s H) (pins (I.erase k)) := by
  refine ⟨fun x hx => pins_zero.mpr (fun he =>
    hx (verts_mono (Finset.subset_insert _ _) (r.sub (Finset.mem_of_mem_erase he)))),?_⟩
  intro A ha hn
  by_cases hsa : s ∈ A
  · exact Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr
      ⟨mem_verts_of_mem hsa hi, .inl (pins_pos.mpr (Finset.mem_erase.mpr ⟨ik,hs hi⟩))⟩,
      j, Finset.mem_filter.mpr
      ⟨mem_verts_of_mem hsa hj, .inl (pins_pos.mpr (Finset.mem_erase.mpr ⟨jk,hs hj⟩))⟩, ij⟩
  have haH : A ⊆ H := by
    intro z hz
    exact (Finset.mem_insert.mp (ha hz)).resolve_left (fun e => hsa (e ▸ hz))
  apply (r.sufficient.2 A haH hn).trans
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxa,hx⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hxa,?_⟩
  rcases hx with h|h
  · by_cases hxk : x = k
    · subst x
      exact .inr (mem_verts_of_mem
        (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hsa⟩) hk)
    · exact .inl (pins_pos.mpr (Finset.mem_erase.mpr ⟨hxk,pins_pos.mp h⟩))
  · exact .inr (verts_mono (Finset.sdiff_subset_sdiff
      (Finset.subset_insert _ _) (Finset.Subset.refl _)) h)

private theorem cost {s : Finset α} (hs : s ⊆ I) (ha : InA (insert s H)) :
    tau H < tau (insert s H) := by
  obtain ⟨T,ht,-⟩ := exists_tauSet ha.edges_nonempty
  have htH : IsTransversal H T := fun e he => ht.1 e (Finset.mem_insert_of_mem he)
  have hT := tau_le_card htH
  obtain ⟨x,hx⟩ := ht.1 _ (Finset.mem_insert_self _ _)
  have h := Finset.mem_inter.mp hx
  by_contra! hn
  exact r.cold x (hs h.1) ⟨T,⟨htH,le_antisymm (ht.2.trans_le hn) hT⟩,h.2⟩

theorem forbidden (g : Marks H I)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ¬ F7Free (insert {i,j,k} H) := by
  let s : Finset α := {i,j,k}
  have hs : s ⊆ I := Finset.insert_subset_iff.mpr
    ⟨hi,Finset.insert_subset_iff.mpr ⟨hj,Finset.singleton_subset_iff.mpr hk⟩⟩
  have hsc : s.card = 3 := Finset.card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩
  have hsn : s ∉ H := fun hn => g.sep i hi j hj ij
    (adj_iff_incident.mpr ⟨ij,s,hn,by simp [s],by simp [s]⟩)
  have hc : Connected (insert s H) := Linked.grow r.connected hsn
    (Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨by simp [s],r.sub hi⟩⟩)
  have hv : verts (insert s H) = verts H := by
    rw [verts_insert,Finset.union_eq_right.mpr (hs.trans r.sub)]
  intro hf
  have ha : InA (insert s H) := by
    refine ⟨IsL3_insert g.linear hsc ?_,hf⟩
    intro e he
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have h₁ := Finset.mem_inter.mp hx
    have h₂ := Finset.mem_inter.mp hy
    exact Classical.byContradiction fun xy =>
      g.sep x (hs h₁.2) y (hs h₂.2) xy (adj_iff_incident.mpr ⟨xy,e,he,h₁.1,h₂.1⟩)
  have ht := r.cost hs ha
  have hd : Subcubic (insert s H) := by
    intro x
    rw [deg_insert_fresh hsn]
    split
    next h => have := r.low x (hs h); omega
    next => simpa using g.subcubic x
  have hn : Noncubic (insert s H) := by
    have hne : ¬ I ⊆ s := fun h => by have := Finset.card_le_card h; have := r.card; omega
    obtain ⟨l,hl,hl'⟩ := Finset.not_subset.mp hne
    refine ⟨l,hv.symm ▸ r.sub hl,?_⟩
    rw [deg_insert_fresh hsn,ite_eq_right hl']
    have := r.low l hl
    omega
  have hd' := Allowed.of_connected ha hd hn hc
  have hh := r.inserted hs (i := i) (j := j) (k := k)
    (by simp [s]) (by simp [s]) (by simp [s]) ij ik jk
  have hm := Finset.card_insert_of_notMem hsn
  have hE := r.earlier.excess_nonneg hd' hh (by have := r.size; omega)
  have hw := Finset.card_le_card (Finset.inter_subset_right
    (s₁ := verts (insert s H)) (s₂ := I.erase k))
  rw [Finset.card_erase_of_mem hk,r.card] at hw
  rw [Excess_eq,pins_card] at hE
  have hu := r.potential
  have hc₁ := hc.ncomp_eq_one ha
  have hc₂ := r.connected.ncomp_eq_one r.allowed.inA
  unfold U at hE hu
  rw [hv] at hE hw
  omega

theorem block (g : Marks H I) : g.graph.Block (fun p => p ∈ I) :=
  g.block r.allowed.inA.2 r.card (r.forbidden g)

end Residue
end PA757.Four
