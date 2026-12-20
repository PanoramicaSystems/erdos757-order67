import Seven

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}

structure Bud (E : Fam) (x a b : ℕ) : Prop where
  deg1 : deg E x = 1
  edge : ({x,a,b} : Pts) ∈ E
  xa : x ≠ a
  xb : x ≠ b
  ab : a ≠ b

lemma bud (q : InQ E) (hx : deg E x = 1) : ∃ a b, Bud E x a b := by
  obtain ⟨e,he,xe,_⟩ := LeafProof.unique_edge hx
  obtain ⟨a,b,p,r,u,rfl⟩ := residualPair q he xe
  exact ⟨a,b,hx,he,p,r,u⟩

lemma noSelf (E : Fam) (x : ℕ) : x ∉ verts (del E {x}) :=
  fun h => Finset.disjoint_left.mp (verts_del_disjoint E {x}) h (by simp)

lemma keep (h : deg E x = 1) (he : e ∈ F) (sub : F ⊆ E) (xe : x ∈ e) :
    deg F x = 1 := by
  have := degSub sub x
  have := pos (subset_verts he xe)
  omega

lemma linearTwo (q : InQ E) (he : e ∈ E) (hf : f ∈ E) (ne : x ≠ y)
    (xe : x ∈ e) (ye : y ∈ e) (xf : x ∈ f) (yf : y ∈ f) : e = f := by
  by_contra n
  exact ne (Finset.card_le_one_iff.mp (q.l3.linear _ he _ hf n)
    (Finset.mem_inter.mpr ⟨xe,xf⟩) (Finset.mem_inter.mpr ⟨ye,yf⟩))

lemma peelOne (q : InQ E) (gap : (verts E).card = E.card + 2)
    (big : 3 < (verts E).card) (d : deg E x = 1) :
    verts (del E {x}) = (verts E).erase x ∧
    (verts (del E {x})).card + 1 = (verts E).card ∧
    (verts (del E {x})).card = (del E {x}).card + 2 := by
  have m := delCount E x
  have v := Finset.card_erase_add_one (supp (show 0 < deg E x by omega))
  have e := peel_support (q.mono (del_subset E {x})) (delGround (Finset.Subset.refl _) x)
    (by omega) (by omega)
  exact ⟨e,by rw [e]; omega,by rw [e]; omega⟩

namespace Bud
variable (p : Bud E x a b)
include p
lemma swap : Bud E x b a :=
  ⟨p.deg1,by convert p.edge using 1; ext; simp; tauto,p.xb,p.xa,p.ab.symm⟩
lemma vx : x ∈ verts E := subset_verts p.edge (by simp)
lemma va : a ∈ verts E := subset_verts p.edge (by simp)
lemma vb : b ∈ verts E := subset_verts p.edge (by simp)
lemma uniq (he : e ∈ E) (xe : x ∈ e) : e = {x,a,b} := by
  obtain ⟨f,_,_,u⟩ := LeafProof.unique_edge p.deg1
  exact (u _ he xe).trans (u _ p.edge (by simp)).symm

lemma split : E = insert {x,a,b} (del E {x}) := by
  ext e
  simp only [Finset.mem_insert,memD]
  constructor
  · intro he
    by_cases xe : x ∈ e
    · exact Or.inl (p.uniq he xe)
    exact Or.inr ⟨he,xe⟩
  rintro (rfl|h)
  · exact p.edge
  exact h.1

lemma apart (q : InQ E) : Apart (del E {x}) a b := by
  intro e he ae be
  have eq := linearTwo q (memD.mp he).1 p.edge p.ab ae be (by simp) (by simp)
  exact (memD.mp he).2 (by rw [eq]; simp)

lemma degrees (i : ℕ) : deg E i = deg (del E {x}) i + if i ∈ ({x,a,b} : Pts) then 1 else 0 := by
  have n := newTriple (x := a) (y := b) (Finset.Subset.refl _) (noSelf E x)
  exact (congrArg (fun F : Fam => deg F i) p.split).trans (plusDeg n i)

lemma carry (sub : F ⊆ E) (m : ({x,a,b} : Pts) ∈ F) : Bud F x a b :=
  ⟨keep p.deg1 m sub (by simp),m,p.xa,p.xb,p.ab⟩

lemma survive (q : InQ E) (gap : (verts E).card = E.card + 2)
    (big : 3 < (verts E).card) (dy : deg E y = 1) (xy : x ≠ y) :
    Bud (del E {y}) x a b :=
  p.carry (del_subset ..) (memD.mpr ⟨p.edge,
    leaves_separate q gap big p.deg1 dy xy _ p.edge (by simp)⟩)

lemma notOther (q : InQ E) (gap : (verts E).card = E.card + 2)
    (big : 3 < (verts E).card) (dy : deg E y = 1) (xy : x ≠ y) : y ≠ a ∧ y ≠ b := by
  have n := leaves_separate q gap big p.deg1 dy xy _ p.edge (by simp)
  simpa [xy.symm] using n
end Bud

lemma restoreBud (p : Bud E x a b) (t : IsTransversal (del E {x}) T) (m : a ∈ T ∨ b ∈ T) :
    IsTransversal E T := by
  rw [p.split]
  exact addCover t (m.elim (fun u => hit (by simp) u) (fun v => hit (by simp) v))

lemma through (p : Bud E x a b) (t : IsTransversal (del E {x}) T) (m : x ∈ T) :
    IsTransversal E T := by
  rw [p.split]
  exact addCover t (hit (by simp) m)

