module

public import ChainMods

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
The only potential overlap between an old and a new progression consists
of the two anchors. No progression of the eleven-point block uses both.
-/

@[expose] public section

open Erdos757EightFifteenths
namespace PA757.Chain

open FiniteCheck

variable {x d a b c z n m : ℕ} {l : List ℕ}

theorem progression (hd : 0 < d) (hu : Nat.Coprime 269 d)
    (ha : a ∈ extend l x d) (hb : b ∈ extend l x d) (hc : c ∈ extend l x d)
    (hab : a < b) (hbc : b < c) (he : a + c = b + b) :
    (a ∈ old l ∧ b ∈ old l ∧ c ∈ old l) ∨
    (a ∈ copy x d ∧ b ∈ copy x d ∧ c ∈ copy x d ∧
      b ∉ old l ∧ ¬ (a ∈ old l ∧ c ∈ old l)) := by
  rcases relation hu ha hc hb hb he hab.ne hab.ne with ⟨ha,hc,hb,-⟩|⟨ha,hc,hb,-⟩
  · exact .inl ⟨ha,hb,hc⟩
  refine .inr ⟨ha,hb,hc,?_⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  rw [affine_lt hd] at hab hbc
  rw [affine_sum hd] at he
  have hlt := block_range _ hk
  have hinner : ∀ t ∈ block, 0 < t → t < 269 → affine (269*x) d t ∉ old l := by
    intro t ht hp ht' hm
    exact old_added hu hm (show affine (269*x) d t ∈ added x d from
      List.mem_map.mpr ⟨t,interior_mem ht hp ht',rfl⟩) rfl
  refine ⟨hinner j hj (by omega) (by omega),?_⟩
  rintro ⟨hi',hk'⟩
  have h0 : i = 0 := by
    by_contra hn
    exact hinner i hi (by omega) (by omega) hi'
  exact hinner k hk (by omega) (by omega) hk'

theorem extend_good (hl : Good l) (hd : 0 < d) (hu : Nat.Coprime 269 d) (x : ℕ) :
    Good (extend l x d) := by
  have hO : Good (old l) := by
    have he : affine 0 269 = (269 * ·) := by funext t; simp [affine]
    simpa only [he,old] using hl.map 0 (show 0 < 269 by decide)
  have hN : Good (copy x d) := block_good.map _ hd
  intro a ha b hb c hc z hz hab hbc hcz
  refine ⟨?_,?_,?_⟩
  · intro he
    rcases relation hu ha hz hb hc he hab.ne (hab.trans hbc).ne with
      ⟨ha',hz',hb',hc'⟩|⟨ha',hz',hb',hc'⟩
    · exact (hO _ ha' _ hb' _ hc' _ hz' hab hbc hcz).1 he
    exact (hN _ ha' _ hb' _ hc' _ hz' hab hbc hcz).1 he
  · intro he hf
    rcases progression hd hu ha hb hc hab hbc he with
      ⟨ha',hb',hc'⟩|⟨ha',hb',hc',_,hn⟩ <;>
      rcases progression hd hu ha hc hz (hab.trans hbc) hcz hf with
        ⟨ha'',hc'',hz'⟩|⟨ha'',hc'',hz',hn',_⟩
    · exact (hO _ ha' _ hb' _ hc' _ hz' hab hbc hcz).2.1 he hf
    · exact hn' hc'
    · exact hn ⟨ha'',hc''⟩
    exact (hN _ ha' _ hb' _ hc' _ hz' hab hbc hcz).2.1 he hf
  intro he hf
  rcases progression hd hu hb hc hz hbc hcz he with
    ⟨hb',hc',hz'⟩|⟨hb',hc',hz',_,hn⟩ <;>
    rcases progression hd hu ha hb hz hab (hbc.trans hcz) hf with
      ⟨ha',hb'',hz''⟩|⟨ha',hb'',hz'',hn',_⟩
  · exact (hO _ ha' _ hb' _ hc' _ hz' hab hbc hcz).2.2 he hf
  · exact hn' hb'
  · exact hn ⟨hb'',hz''⟩
  exact (hN _ ha' _ hb' _ hc' _ hz' hab hbc hcz).2.2 he hf

theorem Good.is45 (h : Good l) : Is45 (points l : Set ℝ) := by
  intro B hB h4
  have hf := (Finset.finite_toSet (points l)).subset hB
  have he : hf.toFinset.card = 4 := (Set.ncard_eq_toFinset_card _ hf).symm.trans h4
  let e := hf.toFinset.orderEmbOfFin he
  have hv : ∀ i, e i ∈ B := fun i => hf.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ he i)
  have hp : ∀ i, ∃ a ∈ l, (a : ℝ) = e i := fun i => mem_points.mp (hB (hv i))
  obtain ⟨a,ha,ha'⟩ := hp 0
  obtain ⟨b,hb,hb'⟩ := hp 1
  obtain ⟨c,hc,hc'⟩ := hp 2
  obtain ⟨d,hd,hd'⟩ := hp 3
  have hab : (a : ℝ) < b := by rw [ha',hb']; exact e.strictMono (by decide)
  have hbc : (b : ℝ) < c := by rw [hb',hc']; exact e.strictMono (by decide)
  have hcd : (c : ℝ) < d := by rw [hc',hd']; exact e.strictMono (by decide)
  obtain ⟨h1,h2,h3⟩ := h _ ha _ hb _ hc _ hd
    (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hcd)
  apply quad_real hf (ha'.symm ▸ hv 0) (hb'.symm ▸ hv 1) (hc'.symm ▸ hv 2)
    (hd'.symm ▸ hv 3) hab hbc hcd
  · exact_mod_cast h1
  · exact_mod_cast h2
  exact_mod_cast h3

end PA757.Chain

