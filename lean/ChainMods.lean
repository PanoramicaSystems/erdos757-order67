module

public import ChainAPI

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Reduction modulo 269 detects every nontrivial sum crossing the boundary.
-/

@[expose] public section

namespace PA757.Chain

abbrev old (l : List ℕ) := l.map (269 * ·)
abbrev added (x d : ℕ) := core.map (affine (269*x) d)
abbrev copy (x d : ℕ) := block.map (affine (269*x) d)

variable {x d a b c z i j k t u : ℕ} {l : List ℕ}

theorem old_mod (ha : a ∈ old l) : a ≡ 0 [MOD 269] := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)

theorem added_mod (x d i : ℕ) : affine (269*x) d i ≡ d * i [MOD 269] :=
  Nat.mul_add_mod _ _ _

theorem added_in (ha : a ∈ added x d) : a ∈ copy x d := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  exact List.mem_map.mpr ⟨_,core_mem ht,rfl⟩

theorem added_nonzero (hu : Nat.Coprime 269 d) (ha : a ∈ added x d) :
    ¬ a ≡ 0 [MOD 269] := by
  intro he
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  have hv := Nat.modEq_zero_iff_dvd.mp ((added_mod x d t).symm.trans he)
  have h := hu.dvd_of_dvd_mul_left hv
  obtain ⟨hp,hlt⟩ := core_range _ ht
  exact hlt.not_ge (Nat.le_of_dvd hp h)

theorem added_unique (hu : Nat.Coprime 269 d) (ha : a ∈ added x d)
    (hb : b ∈ added x d) (he : a ≡ b [MOD 269]) : a = b := by
  obtain ⟨u,hu',rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hb
  have ht : u ≡ v [MOD 269] := Nat.ModEq.cancel_left_of_coprime hu
    ((added_mod x d u).symm.trans (he.trans (added_mod x d v)))
  rw [Nat.ModEq,Nat.mod_eq_of_lt (core_range _ hu').2,Nat.mod_eq_of_lt (core_range _ hv').2] at ht
  rw [ht]

theorem added_pair (hu : Nat.Coprime 269 d) (ha : a ∈ added x d)
    (hb : b ∈ added x d) : ¬ a + b ≡ 0 [MOD 269] := by
  intro he
  obtain ⟨u,hu',rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hb
  have ht := ((added_mod x d u).add (added_mod x d v)).symm.trans he
  rw [← Nat.mul_add] at ht
  have h0 := hu.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp ht)
  obtain ⟨hp1,hl1⟩ := core_range _ hu'
  obtain ⟨hp2,hl2⟩ := core_range _ hv'
  have hne := core_no_complements _ hu' _ hv'
  obtain ⟨w,hw⟩ := h0
  omega

theorem old_added (hu : Nat.Coprime 269 d) (ha : a ∈ old l) (hb : b ∈ added x d) :
    a ≠ b := by
  intro he
  exact added_nonzero hu hb (he ▸ old_mod ha)

theorem lift_endpoint (hu : Nat.Coprime 269 d) (ha : a ∈ old l)
    (hb : b ∈ added x d) (hc : c ∈ added x d) (hz : z ∈ added x d)
    (he : a + z = b + c) : a ∈ copy x d := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
  have hm := (old_mod ha).add (added_mod x d k)
  rw [he,Nat.zero_add] at hm
  have ht := ((added_mod x d i).add (added_mod x d j)).symm.trans hm
  rw [← Nat.mul_add] at ht
  have hu' : i + j ≡ k [MOD 269] := Nat.ModEq.cancel_left_of_coprime hu ht
  obtain ⟨_,hi'⟩ := core_range _ hi
  obtain ⟨_,hj'⟩ := core_range _ hj
  obtain ⟨_,hk'⟩ := core_range _ hk
  rw [Nat.ModEq,Nat.mod_eq_of_lt hk'] at hu'
  have heq : i + j = k ∨ i + j = k + 269 := by omega
  rcases heq with heq|heq
  · refine List.mem_map.mpr ⟨0,by simp [block],?_⟩
    have h := congrArg (d * ·) heq
    rw [Nat.mul_add] at h
    unfold affine at he ⊢
    omega
  refine List.mem_map.mpr ⟨269,by simp [block],?_⟩
  have h := congrArg (d * ·) heq
  rw [Nat.mul_add,Nat.mul_add] at h
  unfold affine at he ⊢
  omega


private theorem both_old (hu : Nat.Coprime 269 d)
    (ha : a ∈ old l) (hz : z ∈ old l)
    (hb : b ∈ extend l x d) (hc : c ∈ extend l x d)
    (he : a + z = b + c) : b ∈ old l ∧ c ∈ old l := by
  have h0 := (old_mod ha).add (old_mod hz)
  rw [he,Nat.zero_add] at h0
  rcases List.mem_append.mp hb with hb|hb <;> rcases List.mem_append.mp hc with hc|hc
  · exact ⟨hb,hc⟩
  · have h := (((old_mod hb).add (Nat.ModEq.refl c)).symm.trans h0)
    rw [Nat.zero_add] at h
    exact (added_nonzero hu hc h).elim
  · have h := (((Nat.ModEq.refl b).add (old_mod hc)).symm.trans h0)
    rw [Nat.add_zero] at h
    exact (added_nonzero hu hb h).elim
  exact (added_pair hu hb hc h0).elim

private theorem opposed (hu : Nat.Coprime 269 d)
    (ha : a ∈ old l) (hz : z ∈ added x d) (hb : b ∈ old l) (hc : c ∈ extend l x d)
    (he : a + z = b + c) (ne : a ≠ b) : False := by
  have h : a + z ≡ b + c [MOD 269] := by rw [he]
  have hm := ((old_mod ha).add (Nat.ModEq.refl z)).symm.trans
    (h.trans ((old_mod hb).add (Nat.ModEq.refl c)))
  rw [Nat.zero_add,Nat.zero_add] at hm
  rcases List.mem_append.mp hc with hc|hc
  · exact added_nonzero hu hz (hm.trans (old_mod hc))
  have hzc := added_unique hu hz hc hm
  omega

private theorem mixed_one (hu : Nat.Coprime 269 d)
    (ha : a ∈ extend l x d) (hz : z ∈ extend l x d)
    (hb : b ∈ extend l x d) (hc : c ∈ extend l x d)
    (he : a + z = b + c) (nab : a ≠ b) (nac : a ≠ c)
    (hn : ¬ (a ∈ old l ∧ z ∈ old l ∧ b ∈ old l ∧ c ∈ old l)) : a ∈ copy x d := by
  rcases List.mem_append.mp ha with ha|ha
  · rcases List.mem_append.mp hz with hz|hz
    · exact (hn ⟨ha,hz,both_old hu ha hz hb hc he⟩).elim
    rcases List.mem_append.mp hb with hb|hb'
    · exact (opposed hu ha hz hb hc he nab).elim
    rcases List.mem_append.mp hc with hc|hc
    · exact (opposed hu ha hz hc hb (by omega) nac).elim
    exact lift_endpoint hu ha hb' hc hz he
  exact added_in ha

theorem relation (hu : Nat.Coprime 269 d)
    (ha : a ∈ extend l x d) (hz : z ∈ extend l x d)
    (hb : b ∈ extend l x d) (hc : c ∈ extend l x d)
    (he : a + z = b + c) (nab : a ≠ b) (nac : a ≠ c) :
    (a ∈ old l ∧ z ∈ old l ∧ b ∈ old l ∧ c ∈ old l) ∨
    (a ∈ copy x d ∧ z ∈ copy x d ∧ b ∈ copy x d ∧ c ∈ copy x d) := by
  by_cases hn : a ∈ old l ∧ z ∈ old l ∧ b ∈ old l ∧ c ∈ old l
  · exact .inl hn
  exact .inr ⟨mixed_one hu ha hz hb hc he nab nac hn,
    mixed_one hu hz ha hb hc (by omega) (by omega) (by omega) (by tauto),
    mixed_one hu hb hc ha hz he.symm (by omega) (by omega) (by tauto),
    mixed_one hu hc hb ha hz (by omega) (by omega) (by omega) (by tauto)⟩

end PA757.Chain

