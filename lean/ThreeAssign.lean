module

public import Hall

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.

Three links and one joining edge on three pieces. A finite, purely
relational version of the last assignment in the connected-deletion proof.
-/

@[expose] public section

namespace PA757

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

theorem card_three_rest {D : Finset ι} {i : ι} (hd : D.card = 3) (hi : i ∈ D) :
    ∃ j ∈ D, ∃ k ∈ D, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ D = {i,j,k} := by
  obtain ⟨j,k,hjk,hjk'⟩ := Finset.card_eq_two.mp
    (show (D.erase i).card = 2 by rw [Finset.card_erase_of_mem hi, hd])
  have hj : j ∈ D.erase i := by rw [hjk']; simp
  have hk : k ∈ D.erase i := by rw [hjk']; simp
  obtain ⟨hij,hj'⟩ := Finset.mem_erase.mp hj
  obtain ⟨hik,hk'⟩ := Finset.mem_erase.mp hk
  exact ⟨j,hj',k,hk',hij.symm,hik.symm,hjk,by rw [← hjk',Finset.insert_erase hi]⟩

theorem card_three_last {D : Finset ι} {i j : ι}
    (hd : D.card = 3) (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j) :
    ∃ k ∈ D, i ≠ k ∧ j ≠ k ∧ D = {i,j,k} := by
  have hj' : j ∈ D.erase i := Finset.mem_erase.mpr ⟨hne.symm,hj⟩
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp (show ((D.erase i).erase j).card = 1 by
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, hd])
  have hkm : k ∈ (D.erase i).erase j := by rw [hk]; simp
  obtain ⟨hjk,hki⟩ := Finset.mem_erase.mp hkm
  obtain ⟨hik,hk'⟩ := Finset.mem_erase.mp hki
  exact ⟨k,hk',hik.symm,hjk.symm,by rw [← hk, Finset.insert_erase hj', Finset.insert_erase hi]⟩

/-- Only A can accept e. The nonemptiness of the options is given separately. -/
def OnlyAt (P : Finset β) (R : β → ι → Prop) (A : β) (e : ι) : Prop :=
  ∀ B ∈ P, B ≠ A → ¬ R B e

/-- Assumptions that would obstruct all assignments. R is incidence,
J simultaneous acceptance with the joining edge, T acceptance of two
links, and small the pieces of potential at most one. -/
structure BlockedThree (P : Finset β) (D : Finset ι) (R J : β → ι → Prop)
    (T : β → ι → ι → Prop) (small : β → Prop) : Prop where
  pieces : P.card = 3
  links : D.card = 3
  incident : ∀ A ∈ P, ∃ e ∈ D, R A e
  atMostOne : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → small A ∨ small B
  internal : ∀ A ∈ P, ∀ e ∈ D, OnlyAt P R A e → J A e
  twoInternal : ∀ A ∈ P, ∀ e ∈ D, ∀ f ∈ D, e ≠ f →
    OnlyAt P R A e → OnlyAt P R A f → T A e f
  triangle : ∀ A ∈ P, small A → ∀ e ∈ D, ∀ f ∈ D, e ≠ f →
    R A e → R A f → J A e ∨ J A f ∨ T A e f
  blockJ : ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P, A ≠ B → A ≠ C → B ≠ C →
    ∀ e ∈ D, ∀ f ∈ D, ∀ g ∈ D, e ≠ f → e ≠ g → f ≠ g →
      J A e → R B f → R C g → False
  blockT : ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
    ∀ e ∈ D, ∀ f ∈ D, ∀ g ∈ D, e ≠ f → e ≠ g → f ≠ g →
      T A e f → R B g → False

namespace BlockedThree
variable {P : Finset β} {D : Finset ι} {R J : β → ι → Prop}
  {T : β → ι → ι → Prop} {small : β → Prop} {A : β} {e f : ι}

theorem not_only (h : BlockedThree P D R J T small) (ha : A ∈ P) (he : e ∈ D) :
    ¬ OnlyAt P R A e := by
  intro ho
  obtain ⟨B,hb,C,hc,hab,hac,hbc,hP⟩ := card_three_rest h.pieces ha
  obtain ⟨f,hf,g,hg,hef,heg,hfg,hD⟩ := card_three_rest h.links he
  have hj := h.internal A ha e he ho
  have hb' : R B f ∨ R B g := by
    obtain ⟨k,hk,hk'⟩ := h.incident B hb
    have := ho B hb hab.symm
    rw [hD] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    grind
  have hc' : R C f ∨ R C g := by
    obtain ⟨k,hk,hk'⟩ := h.incident C hc
    have := ho C hc hac.symm
    rw [hD] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    grind
  have hfg' := h.blockJ A ha B hb C hc hab hac hbc e he f hf g hg hef heg hfg hj
  have hgf' := h.blockJ A ha B hb C hc hab hac hbc e he g hg f hf heg hef hfg.symm hj
  have hg' : ¬ R B f → ¬ R C f → ¬ R B g := by
    intro h1 h2
    have hfo : OnlyAt P R A f := by
      intro X hx hne
      rw [hP] at hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      grind
    exact h.blockT A ha B hb hab e he f hf g hg hef heg hfg
      (h.twoInternal A ha e he f hf hef ho hfo)
  have hf' : ¬ R B g → ¬ R C g → ¬ R B f := by
    intro h1 h2
    have hgo : OnlyAt P R A g := by
      intro X hx hne
      rw [hP] at hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      grind
    exact h.blockT A ha B hb hab e he g hg f hf heg hef hfg.symm
      (h.twoInternal A ha e he g hg heg ho hgo)
  tauto

theorem can_join (h : BlockedThree P D R J T small) (ha : A ∈ P) (hs : small A)
    (he : e ∈ D) (hf : f ∈ D) (hef : e ≠ f) (hre : R A e) (hrf : R A f) :
    J A e ∨ J A f := by
  rcases h.triangle A ha hs e he f hf hef hre hrf with hh|hh|hh
  · exact Or.inl hh
  · exact Or.inr hh
  obtain ⟨g,hg,heg,hfg,-⟩ := card_three_last h.links he hf hef
  exact (h.not_only ha hg (fun B hb hne =>
    h.blockT A ha B hb hne.symm e he f hf g hg hef heg hfg hh)).elim

/-- A three-by-three binary incidence matrix with nonempty rows and
at least two entries in every column has two distinct perfect matchings.
At least one of the first two rows must then have two possible assignments.
The clauses below also encode which assignments can take the joining edge. -/
private theorem matrix {ae af ag be bf bg ce cf cg je jf jg ke kf kg : Prop}
    (ra : ae ∨ af ∨ ag) (rb : be ∨ bf ∨ bg) (rc : ce ∨ cf ∨ cg)
    (e1 : be ∨ ce) (e2 : ae ∨ ce) (e3 : ae ∨ be)
    (f1 : bf ∨ cf) (f2 : af ∨ cf) (f3 : af ∨ bf)
    (g1 : bg ∨ cg) (g2 : ag ∨ cg) (g3 : ag ∨ bg)
    (a1 : ae → af → je ∨ jf) (a2 : ae → ag → je ∨ jg) (a3 : af → ag → jf ∨ jg)
    (b1 : be → bf → ke ∨ kf) (b2 : be → bg → ke ∨ kg) (b3 : bf → bg → kf ∨ kg)
    (j1 : je → bf → cg → False) (j2 : je → bg → cf → False)
    (j3 : jf → be → cg → False) (j4 : jf → bg → ce → False)
    (j5 : jg → be → cf → False) (j6 : jg → bf → ce → False)
    (k1 : ke → af → cg → False) (k2 : ke → ag → cf → False)
    (k3 : kf → ae → cg → False) (k4 : kf → ag → ce → False)
    (k5 : kg → ae → cf → False) (k6 : kg → af → ce → False) : False := by
  grind

theorem impossible (h : BlockedThree P D R J T small) : False := by
  obtain ⟨X,Y,Z,hxy,hxz,hyz,hP⟩ := Finset.card_eq_three.mp h.pieces
  have hx : X ∈ P := by rw [hP]; simp
  have hy : Y ∈ P := by rw [hP]; simp
  have hz : Z ∈ P := by rw [hP]; simp
  have hex : ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ small A ∧ small B := by
    rcases h.atMostOne X hx Y hy hxy with sx|sy
    · rcases h.atMostOne Y hy Z hz hyz with sy|sz
      · exact ⟨X,hx,Y,hy,hxy,sx,sy⟩
      · exact ⟨X,hx,Z,hz,hxz,sx,sz⟩
    · rcases h.atMostOne X hx Z hz hxz with sx|sz
      · exact ⟨X,hx,Y,hy,hxy,sx,sy⟩
      · exact ⟨Y,hy,Z,hz,hyz,sy,sz⟩
  obtain ⟨A,ha,B,hb,hab,sa,sb⟩ := hex
  obtain ⟨C,hc,hac,hbc,hP'⟩ := card_three_last h.pieces ha hb hab
  obtain ⟨e,f,g,hef,heg,hfg,hD⟩ := Finset.card_eq_three.mp h.links
  have he : e ∈ D := by rw [hD]; simp
  have hf : f ∈ D := by rw [hD]; simp
  have hg : g ∈ D := by rw [hD]; simp
  have hrow : ∀ Q ∈ P, R Q e ∨ R Q f ∨ R Q g := by
    intro Q hq
    obtain ⟨k,hk,ht⟩ := h.incident Q hq
    rw [hD] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact Or.inl ht
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr ht)
  have hcol : ∀ i ∈ D, (R B i ∨ R C i) ∧ (R A i ∨ R C i) ∧ (R A i ∨ R B i) := by
    intro i hi
    have haux : ∀ Q ∈ P, ∃ Z ∈ P, Z ≠ Q ∧ R Z i := by
      intro Q hq
      have hh := h.not_only hq hi
      unfold OnlyAt at hh
      push Not at hh
      exact hh
    have hu := haux A ha
    have hv := haux B hb
    have hw := haux C hc
    rw [hP'] at hu hv hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv hw
    grind
  have ba := h.blockJ A ha B hb C hc hab hac hbc
  have bb := h.blockJ B hb A ha C hc hab.symm hbc hac
  exact matrix (hrow A ha) (hrow B hb) (hrow C hc)
    (hcol e he).1 (hcol e he).2.1 (hcol e he).2.2
    (hcol f hf).1 (hcol f hf).2.1 (hcol f hf).2.2
    (hcol g hg).1 (hcol g hg).2.1 (hcol g hg).2.2
    (h.can_join ha sa he hf hef) (h.can_join ha sa he hg heg) (h.can_join ha sa hf hg hfg)
    (h.can_join hb sb he hf hef) (h.can_join hb sb he hg heg) (h.can_join hb sb hf hg hfg)
    (ba e he f hf g hg hef heg hfg) (ba e he g hg f hf heg hef hfg.symm)
    (ba f hf e he g hg hef.symm hfg heg) (ba f hf g hg e he hfg hef.symm heg.symm)
    (ba g hg e he f hf heg.symm hfg.symm hef) (ba g hg f hf e he hfg.symm heg.symm hef.symm)
    (bb e he f hf g hg hef heg hfg) (bb e he g hg f hf heg hef hfg.symm)
    (bb f hf e he g hg hef.symm hfg heg) (bb f hf g hg e he hfg hef.symm heg.symm)
    (bb g hg e he f hf heg.symm hfg.symm hef) (bb g hg f hf e he hfg.symm heg.symm hef.symm)

end BlockedThree
end PA757
