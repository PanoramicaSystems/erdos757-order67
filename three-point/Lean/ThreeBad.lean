import OneBad
import TwoBad
import ThreeCost

/-!
Three distinct supported points excluded from all minimum covers cost
at least seven slack units. First rule out two of them on one edge at
slack six. Then attach two arms and a leaf to spend six units.
-/

namespace Descent
open Liu757 OpenProblemsLab.HY

namespace ThreeBad

/-- Dropping a common edge keeps both points unavailable. If support
shrinks, its loss pays three units per missing point. -/
theorem separate
    (bound : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
    (prop4 : PropFour ℕ) {E : Family ℕ} {x y : ℕ} (q : InQ E)
    (hx : x ∈ verts E) (hy : y ∈ verts E) (ne : x ≠ y)
    (bx : ¬ Available E x) (byy : ¬ Available E y)
    (ht : 3 * (verts E).card + E.card ≤ 9 * τ E + 6) :
    ∀ e ∈ E, x ∈ e → y ∉ e := by
  intro e he hxe hye
  let F := E.erase e
  have sub : F ⊆ E := Finset.erase_subset e E
  have qf := q.mono sub
  have ce : F.card + 1 = E.card := Finset.card_erase_add_one he
  have vf := verts_mono sub
  have ds : del E {x} ⊆ F := by
    intro d hd
    obtain ⟨hd,hdis⟩ := mem_del.mp hd
    exact Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdis
      (h.symm ▸ hxe) (Finset.mem_singleton_self x),hd⟩
  have cost : τ F = τ E := (q.clean.tau_mono sub).antisymm
    ((unavailable_drop_eq q.clean bx).symm.le.trans (qf.clean.tau_mono ds))
  have bad (u : ℕ) (hu : u ∈ e) (bu : ¬ Available E u) : ¬ Available F u := by
    rintro ⟨T,hT,huT⟩
    refine bu ⟨T,⟨?_,hT.2.trans cost⟩,huT⟩
    intro d hd
    by_cases h : d = e
    · subst d
      exact ⟨u,Finset.mem_inter.mpr ⟨hu,huT⟩⟩
    exact hT.1 _ (Finset.mem_erase.mpr ⟨h,hd⟩)
  have bfx := bad x hxe bx
  have bfy := bad y hye byy
  by_cases same : verts F = verts E
  · have h := two_bad bound prop4 qf (same.symm ▸ hx) (same.symm ▸ hy) ne bfx bfy
    rw [same] at h
    omega
  have lost : (verts F).card < (verts E).card :=
    Nat.lt_of_not_ge (fun h => same (Finset.eq_of_subset_of_card_le vf h))
  have mx : x ∉ verts F := by
    intro h
    have := one_bad bound qf h bfx
    omega
  have myy : y ∉ verts F := by
    intro h
    have := one_bad bound qf h bfy
    omega
  have h2 := Finset.card_le_card (Finset.insert_subset hx (Finset.insert_subset hy vf))
  rw [Finset.card_insert_of_notMem (by simp [ne,mx]),Finset.card_insert_of_notMem myy] at h2
  have := bound qf
  omega

private lemma added {E : Family ℕ} {x y : ℕ} (hx : x ∈ verts E)
    (hy : y ∈ verts E) (p : ℕ) :
    verts (insert {p,x,y} E) = insert p (verts E) := by
  ext i
  rw [Finset.mem_insert]
  constructor
  · intro hi
    obtain ⟨e,he,hie⟩ := mem_verts.mp hi
    rcases Finset.mem_insert.mp he with rfl|he
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hie
      rcases hie with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr hx
      · exact Or.inr hy
    exact Or.inr (subset_verts he hie)
  rintro (rfl|hi)
  · exact mem_verts.mpr ⟨_,Finset.mem_insert_self ..,Finset.mem_insert_self ..⟩
  exact verts_mono (Finset.subset_insert ..) hi

/-- Both arms can be peeled once the top leaf has been removed. -/
theorem attach {E : Family ℕ} {x y z a b t : ℕ}
    (q : InQ E) (hx : x ∈ verts E) (hy : y ∈ verts E) (hz : z ∈ verts E)
    (xy : ∀ e ∈ E, x ∈ e → y ∉ e) (xz : ∀ e ∈ E, x ∈ e → z ∉ e)
    (fresh : Disjoint ({a,b,t} : Finset ℕ) (verts E))
    (nd : [a,b,t,x,y,z].Nodup) :
    let J := insert {t,a,b} (insert {b,x,z} (insert {a,x,y} E))
    InQ J ∧ deg J t = 1 ∧ (verts J).card = (verts E).card + 3 ∧
      J.card ≤ E.card + 3 := by
  let F : Family ℕ := insert {a,x,y} E
  let G : Family ℕ := insert {b,x,z} F
  have na : a ∉ verts E := Finset.disjoint_left.mp fresh (by simp)
  have nb : b ∉ verts E := Finset.disjoint_left.mp fresh (by simp)
  have nt : t ∉ verts E := Finset.disjoint_left.mp fresh (by simp)
  simp [List.nodup_cons] at nd
  have qf : InQ F := leafQ q na (by grind) (by grind) (by grind) xy
  have vf : verts F = insert a (verts E) := added hx hy a
  have nbf : b ∉ verts F := by rw [vf,Finset.mem_insert]; grind
  have qg : InQ G := by
    refine leafQ qf nbf (by grind) (by grind) (by grind) ?_
    intro e he hxe hze
    rcases Finset.mem_insert.mp he with rfl|he
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hze
      grind
    exact xz _ he hxe hze
  have sf : verts E ⊆ verts F := verts_mono (Finset.subset_insert ..)
  have vg : verts G = insert b (verts F) := added (sf hx) (sf hz) b
  have ntg : t ∉ verts G := by rw [vg,vf]; simp only [Finset.mem_insert]; grind
  have qj : InQ (insert {t,a,b} G) := by
    refine leafQ qg ntg (by grind) (by grind) (by grind) ?_
    intro e he hae hbe
    rcases Finset.mem_insert.mp he with rfl|he
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hae
      grind
    exact nbf (subset_verts he hbe)
  have va : a ∈ verts G := by rw [vg,vf]; simp
  have vb : b ∈ verts G := by rw [vg]; simp
  refine ⟨qj,?_,?_,?_⟩
  · change deg (insert {t,a,b} G) t = 1
    have hf : G.filter (fun e => t ∈ e) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun _ h hm => ntg (subset_verts h hm))
    simp [deg,Finset.filter_insert,hf]
  · change (verts (insert {t,a,b} G)).card = _
    rw [added va vb,Finset.card_insert_of_notMem ntg,vg,Finset.card_insert_of_notMem nbf,
      vf,Finset.card_insert_of_notMem na]
  · have c1 : F.card ≤ E.card + 1 := Finset.card_insert_le ..
    have c2 : G.card ≤ F.card + 1 := Finset.card_insert_le ..
    change (insert {t,a,b} G).card ≤ _
    have c3 := Finset.card_insert_le ({t,a,b} : Finset ℕ) G
    omega

end ThreeBad

/-- Three excluded support points force at least seven units of slack. -/
theorem three_bad
    (bound : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
    (prop4 : PropFour ℕ) {E : Family ℕ} {x y z : ℕ} (q : InQ E)
    (hx : x ∈ verts E) (hy : y ∈ verts E) (hz : z ∈ verts E)
    (nd : [x,y,z].Nodup)
    (bx : ¬ Available E x) (byy : ¬ Available E y) (bz : ¬ Available E z) :
    9 * τ E + 7 ≤ 3 * (verts E).card + E.card := by
  by_contra! h
  have ht : 3 * (verts E).card + E.card ≤ 9 * τ E + 6 := by omega
  simp [List.nodup_cons] at nd
  have xy := ThreeBad.separate bound prop4 q hx hy (by grind) bx byy ht
  have xz := ThreeBad.separate bound prop4 q hx hz (by grind) bx bz ht
  let m := (verts E).sup id
  let a := m + 1
  let b := m + 2
  let t := m + 3
  have upper (w : ℕ) (hw : w ∈ verts E) : w ≤ m := Finset.le_sup (f := id) hw
  have fresh : Disjoint ({a,b,t} : Finset ℕ) (verts E) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    have := upper _ he
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    omega
  have allnd : [a,b,t,x,y,z].Nodup := by
    have h1 := upper _ hx
    have h2 := upper _ hy
    have h3 := upper _ hz
    simp [List.nodup_cons]
    omega
  obtain ⟨qj,leaf,vc,ec⟩ := ThreeBad.attach q hx hy hz xy xz fresh allnd
  have cost := three_cost q.clean bx byy bz fresh allnd
  exact tight_no_leaf bound prop4 qj (by omega) t leaf

end Descent
