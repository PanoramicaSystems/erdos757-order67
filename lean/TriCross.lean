import TriSide
/- Resolving the two-side case and summarizing the cut-free one.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem Trio.across (s : Trio T D b) (he : Prior M) (l : Light M N)
    (hm : T.card + 2 < M) (hn : T.card + 2 < N) (v : cost T b ≤ 225)
    (cross : Across T D) : Vector T 6 2 2 := by
  obtain ⟨A,B,eq,ne,hit⟩ := cross
  have ha : A ∈ comps T := by rw [eq];simp
  have hb : B ∈ comps T := by rw [eq];simp
  have ta := s.side he (by omega) (by omega) ha hb ne hit
  have tb := s.side he (by omega) (by omega) hb ha ne.symm (fun e h => (hit e h).symm)
  have wa := ta.three
  have wb := tb.three
  rw [weight_restrictMarks] at wa wb
  have w := sum_weight_comps s.a.inA b
  rw [eq,Finset.sum_pair ne,s.w] at w
  have price := sum_cost s.a.inA b
  rw [eq,Finset.sum_pair ne] at price
  have side : ∀ C ∈ comps T, TriangleMarks C (restrictMarks C b) → weight C b = 3 →
      cost C b ≤ 128 → Vector C 3 1 1 ∧ cost C b = 97 := by
    intro C hc tri wh ch
    have := Finset.card_le_card (isClosedIn_of_mem_comps hc).1
    simpa only [cost_restrict] using tri.one l he (s.a.component hc)
      (connected_component s.a.inA hc) (s.s.component hc) (s.lm.piece hc) (by omega)
      (by omega) (by rwa [cost_restrict]) (by rwa [weight_restrictMarks])
  have va := side A ha ta (by omega)
  have vb := side B hb tb (by omega)
  have pa : 97 ≤ cost A b := by by_contra h; have := (va (by omega)).2; omega
  have pb : 97 ≤ cost B b := by by_contra h; have := (vb (by omega)).2; omega
  obtain ⟨a,c,d⟩ := (va (by omega)).1
  obtain ⟨e,f,g⟩ := (vb (by omega)).1
  have tot := s.a.inA.edges_nonempty
  have x := sum_card_verts_comps tot
  have y := sum_card_comps tot
  have z := tau_eq_sum_comps tot
  rw [eq,Finset.sum_pair ne] at x y z
  exact ⟨by omega,by omega,by omega⟩

structure Unary (K T : sys) : Prop where
  a : Allowed T
  c : CutFree T
  leaf : ∃ u, deg T u = 1
  size : T.card + 5 = K.card
  drop : tau T + 2 = tau K
  gone : (verts T).card + 4 = (verts K).card
  loss : J K ≤ J T + 1
  price : val T ≤ val K - 7
  fail : ∃ D b, Trio T D b

theorem Post.across (s : Post K T D b u) (l : Light M N) (he : Prior M)
    (hm : K.card ≤ M) (hn : K.card ≤ N) (v : val K ≤ 52)
    (cross : Across T D) : Vector K 10 7 4 := by
  have := s.small
  have := s.price
  obtain ⟨x,y,z⟩ := s.toTrio.across he l (by omega) (by omega) (by omega) cross
  have := s.drop
  have := s.gone
  exact ⟨by omega,by omega,by omega⟩

theorem Post.free_case (s : Post K T D b u) (c : CutFree T) : Unary K T := by
  have h := s.price
  have w := s.w
  rw [cost_eq] at h
  have j := s.close.any_loss s.sub
  simp only [Finset.sdiff_self,Finset.card_empty,add_zero] at j
  exact ⟨s.a,c,⟨u,s.leaf⟩,s.small,s.drop,s.gone,j,by omega,D,b,s.toTrio⟩

#print axioms Post.across
#print axioms Post.free_case
end PA757.Review.Psi
