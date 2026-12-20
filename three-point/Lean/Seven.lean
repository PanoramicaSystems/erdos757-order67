import Four

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

lemma degreeOne (he : e ∈ E) (hx : x ∈ e) (uniq : ∀ f ∈ E, x ∈ f → f = e) : deg E x = 1 := by
  unfold deg
  apply Finset.card_eq_one.mpr
  refine ⟨e,?_⟩
  ext f
  simp only [Finset.mem_filter,Finset.mem_singleton]
  exact ⟨fun h => uniq f h.1 h.2,by rintro rfl; exact ⟨he,hx⟩⟩

lemma peelLeaf (p : Whole E t g) (he : e ∈ E) (de : Disjoint e (Block.inside g))
    (hx : x ∈ e) (uniq : ∀ f ∈ E, x ∈ f → f = e ∨ f ∈ Block.edges g t) :
    deg (del E (Block.inside g)) x = 1 := by
  apply degreeOne (mem_del.mpr ⟨he,de⟩) hx
  intro f hf xf
  exact (uniq f (mem_del.mp hf).1 xf).resolve_right fun b =>
    (mem_inc.mp (p.rem.contact b)).2 (mem_del.mp hf).2

variable [laws : Laws]
include laws

lemma State.positive (h : State E V s) (d : deg E x = 1) : 0 < s := by
  by_contra! b
  obtain rfl : s = 0 := by omega
  exact h.notLeaf _ d

/-- Only the order of A is needed. There is no need to distinguish the
three rows of the core or recover the original pencil isomorphism. -/
lemma Oriented.seven (o : Oriented H A B x y z) : (verts A).card = 7 := by
  have k := o.toCut
  obtain ⟨a,b,c,i,j,l,r,nd,fr⟩ := fresh_seven (verts A)
  have f : Disjoint ({a,b,c} : Pts) (verts A) := fr.mono_left (by simp [Finset.insert_subset_iff])
  have fa : a ∉ verts A := Finset.disjoint_left.mp f (by simp)
  have fb : b ∉ verts A := Finset.disjoint_left.mp f (by simp)
  have all : [a,b,c,x,y,z].Nodup := by
    have x' := k.ax
    have y' := k.ay
    have z' := k.az
    have := k.xy
    have := k.xz
    have := k.yz
    simp [List.nodup_cons] at f nd ⊢
    grind
  let J := insert {c,a,b} (insert {b,x,z} (insert {a,x,y} A))
  obtain ⟨q,leaf,vc,mc⟩ := ThreeBad.attach k.qa k.ax k.ay k.az o.apart o.flip.apart f all
  change InQ J at q
  change deg J c = 1 at leaf
  change (verts J).card = _ at vc
  change J.card ≤ _ at mc
  have pr : τ A + 2 ≤ τ J := three_cost k.qa.clean o.fx o.fy o.fz f all
  obtain ⟨s,h⟩ := state q (Finset.Subset.refl _)
  have := h.positive leaf
  have := o.left.eq
  have := h.eq
  have gap := o.gaps.1
  obtain rfl : s = 1 := by omega
  obtain ⟨t,g,p⟩ := h.whole (by omega) leaf
  have top : ({c,a,b} : Pts) ∈ J := by simp [J]
  have arm1 : ({a,x,y} : Pts) ∈ J := by simp [J]
  have arm2 : ({b,x,z} : Pts) ∈ J := by simp [J]
  have de := p.leafAway h leaf top (by simp)
  have ao : a ∉ Block.inside g := Finset.disjoint_left.mp de (by simp)
  have bo : b ∉ Block.inside g := Finset.disjoint_left.mp de (by simp)
  have xi : x ∈ Block.inside g := by
    by_contra nx
    have n1 : ({a,x,y} : Pts) ∉ Block.edges g t := fun u =>
      nx (Whole.oneOutside (x := a) (y := x) u (by simp) (by simp) (fun e => fa (e.symm ▸ k.ax)) ao)
    have n2 : ({b,x,z} : Pts) ∉ Block.edges g t := fun u =>
      nx (Whole.oneOutside (x := b) (y := x) u (by simp) (by simp) (fun e => fb (e.symm ▸ k.ax)) bo)
    have sub : Block.edges g t ⊆ A := by
      intro e he
      have m := p.sub he
      simp only [J,Finset.mem_insert] at m
      rcases m with rfl|rfl|rfl|m
      · exact ((mem_inc.mp (p.rem.contact he)).2 de).elim
      · exact (n2 he).elim
      · exact (n1 he).elim
      exact m
    have r' := p.ofSub (show A ⊆ J by unfold J; exact
      ((Finset.subset_insert ..).trans (Finset.subset_insert ..)).trans (Finset.subset_insert ..)) sub
    have d := k.off r'.rem.used nx (Finset.disjoint_left.mp (p.away arm1 n1) (by simp))
      (Finset.disjoint_left.mp (p.away arm2 n2) (by simp))
    apply k.tight.block (f := ∅) r' k.subA
    intro e he ne hi
    rw [k.eq] at he
    exact (hi (d.mono_left (subset_verts ((Finset.mem_union.mp he).resolve_left ne)))).elim
  have b1 := p.on arm1 (by simp) xi
  have b2 := p.on arm2 (by simp) xi
  have iso : ∀ u ∈ ({a,b} : Pts), deg (del J (Block.inside g)) u = 1 := by
    intro u hu
    have un : u ∉ verts A := Finset.disjoint_left.mp f (by simp at hu; rcases hu with rfl|rfl <;> simp)
    apply peelLeaf p top de (Finset.mem_insert_of_mem hu)
    intro e he ue
    simp only [J,Finset.mem_insert] at he
    rcases he with rfl|rfl|rfl|m
    · exact Or.inl rfl
    · exact Or.inr b2
    · exact Or.inr b1
    exact (un (subset_verts m ue)).elim
  obtain ⟨s',_,v⟩ := p.strip h (by decide)
  have full := s'.full (by decide)
  have cnt := p.count
  have g2 : (verts (del J (Block.inside g))).card = (del J (Block.inside g)).card + 2 := by
    rw [full]; omega
  have u := Finset.card_le_card p.rem.used
  have bigA := k.qa.gap A (Finset.Subset.refl _) (Finset.card_pos.mp (by have := k.ca; omega))
  have ta := o.left.eq
  have ab : a ≠ b := by clear * - all; simp [List.nodup_cons] at all; grind
  by_contra hn
  have gt : 3 < (verts (del J (Block.inside g))).card := by rw [full]; omega
  exact leaves_separate s'.q g2 gt (iso a (by simp)) (iso b (by simp)) ab _
    (mem_del.mpr ⟨top,de⟩) (by simp) (by simp)

