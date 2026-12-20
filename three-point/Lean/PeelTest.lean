import FourTest
namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}
variable {i j k l m n : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

/-- Once the peeled vertex is external, gap two after block deletion
forces its edge to be external too. Reapply this down the peeling order. -/
lemma peelBlock (q : InQ (insert {i,a,b} E)) (sub : verts E ⊆ V)
    (fi : i ∉ V) (ha : a ∈ V) (hb : b ∈ V)
    (large : 10 ≤ V.card) (gap : V.card = E.card + 3)
    (p : Whole (insert {i,a,b} E) t g) :
    Whole E t g ∧ a ∉ Block.inside g ∧ b ∉ Block.inside g := by
  have nf : i ∉ verts E := fun h => fi (sub h)
  have leaf : deg (insert {i,a,b} E) i = 1 := leafAdded nf
  have out := p.leaf leaf
  have hs := tripleGround (a := i) sub ha hb
  have sz := Finset.card_sdiff_add_card_eq_card (p.rem.used.trans hs)
  have := p.rem.seven
  have := p.count
  have := Finset.card_insert_of_notMem fi
  have := Finset.card_insert_of_notMem (newTriple (x := a) (y := b) sub fi)
  have full := peel_support (q.mono (del_subset _ (Block.inside g))) (LeafProof.ground_del hs _)
    (by omega) (by omega)
  have alive : i ∈ verts (del (insert {i,a,b} E) (Block.inside g)) := by
    rw [full]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self ..,out⟩
  have no := (p.stillLeaf leaf alive).2
  have n : ({i,a,b} : Pts) ∉ Block.edges g t :=
    fun h => no (subset_verts h (by simp))
  have d' := p.away (Finset.mem_insert_self ..) n
  refine ⟨p.ofSub (Finset.subset_insert ..) ?_,Finset.disjoint_left.mp d' (by simp),
    Finset.disjoint_left.mp d' (by simp)⟩
  intro e he
  exact (Finset.mem_insert.mp (p.sub he)).resolve_left fun h => n (h ▸ he)

lemma test4Off (p : Pairs E V a b c d) (sub : verts E ⊆ V)
    (fr : Disjoint ({i,j,k,l} : Pts) V) (nd : [i,j,k,l].Nodup)
    (q : InQ (test4 E a b c d i j k l)) (big : 10 ≤ V.card) (gap : V.card = E.card + 3)
    (w' : Whole (test4 E a b c d i j k l) t g) :
    Whole E t g ∧ a ∉ Block.inside g ∧ b ∉ Block.inside g ∧
    c ∉ Block.inside g ∧ d ∉ Block.inside g := by
  simp [List.nodup_cons] at fr nd
  have fi : i ∉ V := fr.1
  have fj : j ∉ insert i V := by simp; grind
  have fk : k ∉ insert j (insert i V) := by simp; grind
  have fl : l ∉ insert k (insert j (insert i V)) := by simp; grind
  have s1 := tripleGround (a := i) sub p.ha p.hb
  have s2 := tripleGround (a := j) s1 (Finset.mem_insert_of_mem p.hc) (Finset.mem_insert_of_mem p.hd)
  have s3 := tripleGround (a := k) s2 (show i ∈ insert j (insert i V) by simp)
    (show c ∈ insert j (insert i V) by simp [p.hc])
  have := Finset.card_insert_of_notMem fi
  have := Finset.card_insert_of_notMem fj
  have := Finset.card_insert_of_notMem fk
  have := Finset.card_insert_of_notMem (newTriple (x := a) (y := b) sub fi)
  have := Finset.card_insert_of_notMem (newTriple (x := c) (y := d) s1 fj)
  have := Finset.card_insert_of_notMem (newTriple (x := i) (y := c) s2 fk)
  unfold test4 at q w'
  have q3 := q.mono (Finset.subset_insert ..)
  have q2 := q3.mono (Finset.subset_insert ..)
  have q1 := q2.mono (Finset.subset_insert ..)
  obtain ⟨w3,_,_⟩ := peelBlock q s3 fl (by simp) (by simp) (by omega) (by omega) w'
  obtain ⟨w2,_,_⟩ := peelBlock q3 s2 fk (by simp) (by simp [p.hc]) (by omega) (by omega) w3
  obtain ⟨w1,hc,hd⟩ := peelBlock q2 s1 fj (by simp [p.hc]) (by simp [p.hd]) (by omega) (by omega) w2
  obtain ⟨w0,ha,hb⟩ := peelBlock q1 sub fi p.ha p.hb big gap w1
  exact ⟨w0,ha,hb,hc,hd⟩
