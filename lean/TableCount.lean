import TableForbidden
/- Reading degrees and rejecting double leaves in a nontrivial cut-free system.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

def occ (G : Grid) (i : ℕ) := G.countP fun e => e.contains i

theorem Chart.nd (c : Chart H G n f) (m : G.length = H.card) : (G.map (put f)).Nodup := by
  let s := G.map (put f)
  have eq : s.toFinset.card = s.length := by rw [show s.toFinset = H from c.eq.symm];simp [s,m]
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m:=(s:Multiset link))).mp eq

theorem Chart.degree (c : Chart H G n f) (m : G.length = H.card) (hi : i < n) :
    deg H (f i) = occ G i := by
  have nd := c.nd m
  rw [deg,c.eq,build,nd.card_eq_countP,List.countP_map]
  apply List.countP_congr
  intro e he
  change decide (f i ∈ put f e) = true ↔ e.contains i = true
  rw [decide_eq_true_eq,c.mem hi he,List.contains_iff_mem]

theorem Chart.share (c : Chart H G n f) (notOpen : openPair G i j = false) :
    Share H (f i) (f j) := by
  by_contra no
  have b : openPair G i j := by
    apply List.all_eq_true.mpr
    intro e he
    by_cases q : i ∈ e
    · have nn : j ∉ e := fun q' => no ⟨_,c.edge he,put_mem.mpr ⟨i,q,rfl⟩,put_mem.mpr ⟨j,q',rfl⟩⟩
      simp [nn]
    simp [q]
  exact Bool.noConfusion (notOpen.symm.trans b)

theorem Chart.open_iff (c : Chart H G n f) (hi : i < n) (hj : j < n) :
    openPair G i j ↔ ¬Share H (f i) (f j) := by
  constructor
  · rintro yes ⟨u,hu,h1,h2⟩
    rw [c.eq] at hu
    obtain ⟨e,he,rfl⟩ := build_mem.mp hu
    have := List.all_eq_true.mp yes e he
    simp [(c.mem hi he).mp h1,(c.mem hj he).mp h2] at this
  intro no
  exact Bool.eq_true_of_not_eq_false (fun h => no (c.share h))

def loose (n : ℕ) (G : Grid) (i j : ℕ) :=
  decide (i < n) && decide (j < n) && i != j && !openPair G i j && occ G i == 1 && occ G j == 1

theorem loose.deny (c : Chart H G n f) (m : G.length = H.card) (a : InA H)
    (s : CutFree H) (many : 1 < H.card) (bad : loose n G i j) : False := by
  simp only [loose,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,Bool.not_eq_true'] at bad
  obtain ⟨⟨⟨⟨⟨hi,hj⟩,ne⟩,sh⟩,oi⟩,oj⟩ := bad
  obtain ⟨e,he,ie,je⟩ := c.share sh
  have single := s.double_leaf a he ie je (fun eq => ne (c.same hi hj eq))
    ((c.degree m hi).trans oi) ((c.degree m hj).trans oj)
  rw [single,Finset.card_singleton] at many
  omega

#print axioms loose.deny
end PA757.Review.Tables
