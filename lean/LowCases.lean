import LinkTotals
/- The last binary reduction and the complete list of low-table moves.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem Prior.pair_data (he : Prior M) (a : Allowed K) (c : CutFree K) (m : K.card ≤ M)
    (v : val K ≤ 107) (hx : x ∈ verts K) (hy : y ∈ verts K)
    (ip : Incomp K x y) (ds : 4 ≤ deg K x + deg K y) :
    let H := del K {x,y}
    (isolates K {x,y}).card = 0 ∧ x ≠ y ∧ tau H + 1 = tau K ∧
      (verts H).card + 2 = (verts K).card ∧ H.card + 3 ≤ K.card ∧
      cost H (remark K H 0) ≤ val K + 67 := by
  have av := he.all_free a c m (by omega) _ hx
  have ne := av.ne_of_incomp ip
  have h := cost_pair a.inA hx hy ne 0
  simp only [Pi.zero_apply,Nat.cast_zero] at h
  have h0 := incomp_del_le a.inA ne ip
  have sb := pair_subset hx hy
  have := deleted he a c m sb (by simp)
  have := pair_loss_le a.inA ne
  have := Finset.card_sdiff_add_card_eq_card (del_subset K {x,y})
  have hv := card_verts_eq_del sb
  rw [Finset.card_pair ne] at hv
  dsimp only
  unfold val at *
  exact ⟨by omega,ne,by omega,by omega,by omega,by omega⟩

theorem Prior.low_pair (he : Prior M) (ten : TenLeaf) (a : Allowed K) (c : CutFree K)
    (m : K.card ≤ M) (v : val K ≤ 63) (hx : x ∈ verts K) (hy : y ∈ verts K)
    (ip : Incomp K x y) (d4 : deg K x + deg K y = 4) : ∃ A B, Binary K A B := by
  obtain ⟨iso,ne,drop,gone,sz,price⟩ := he.pair_data a c m (by omega) hx hy ip d4.ge
  have av := he.all_free a c m (by omega) _ hx
  have l := he.light ten (M+1)
  have sp := del_ssubset (pair_subset hx hy) (by simp)
  by_cases sh : Share K x y
  · obtain ⟨z,e,f,r,_⟩ := five_from_links a c hx hy ne sh d4 iso av
    have bill := (Narrow.pair sh).incomp a.inA hx hy ne ip
    have hl := (Narrow.pair sh).loss
    have n := pair_loss_share a.inA ne sh
    have tot := Finset.card_sdiff_add_card_eq_card sp.1
    obtain ⟨A,B,_,_,_,g⟩ := r.low he l (by omega) (by omega) (by omega)
    have := g.price
    have := g.sides.n
    have := g.sides.m
    have := g.sides.t
    have := g.sides.j
    exact ⟨A,B,g.left.a,g.right.a,g.left.c,g.right.c,g.left.pair,g.right.pair,g.left.min,
      g.right.min,by omega,by omega,by omega,by omega,by omega⟩
  exfalso
  have hd : (verts K \ verts (del K {x,y})).card ≤ 2 := by
    rw [removed_count (pair_subset hx hy),Finset.card_pair ne,iso]
  apply av.not_meet_links a.inA (del_pair_subset K x y)
  exact l.serve he (a.mono sp.1) (c.remark sp) ((low_zero K).remarkable a sp.1)
    (linkDemands_marks 0) (linkDemands_pairList a.inA hd) (linkDemands_freePairs a.inA sp.1)
    (fun _ h => linkDemands_of_del_size a.inA h) (by omega) (by omega)
    (.inr ⟨by omega,fun _ h => nonadj_links a.inA sh iso h⟩)

def LowKind (K : sys) := (∃ u, deg K u = 1) ∨ HasPair K

theorem Prior.low_cases (he : Prior M) (ten : TenLeaf) (a : Allowed K) (c : CutFree K)
    (m : K.card ≤ M) (v : val K ≤ 52) (k : LowKind K) : K.card = 1 ∨ LeafCases K := by
  by_cases one : K.card = 1
  · exact Or.inl one
  right
  by_cases leaf : ∃ u, deg K u = 1
  · obtain ⟨u,du⟩ := leaf
    obtain ⟨x,y,edge,ux,uy,xy⟩ := leaf_triple a.inA du
    have hu : u ∈ ({u,x,y}:link) := by simp
    have alt : ∀ w ∈ ({u,x,y}:link), u ≠ w → deg K w = 2 ∨ ∃ A B, Binary K A B := by
      intro w hw ne
      have hv := mem_verts_of_mem edge hw
      have := one_le_deg hv
      have h1 : deg K w ≠ 1 := by
        intro dw
        apply one
        rw [c.double_leaf a.inA edge hu hw ne du dw,Finset.card_singleton]
      have := a.subcubic w
      by_cases d : deg K w = 2
      · exact Or.inl d
      exact .inr (he.low_pair ten a c m (by omega) (mem_verts_of_mem edge hu) hv
        (leaf_incomp du edge hu hw ne) (by omega))
    rcases alt x (by simp) ux with dx|h
    · rcases alt y (by simp) uy with dy|h
      · exact (he.light ten M).leaf_cases he a c m m v edge du dx dy
      exact .inr (.inl h)
    exact .inr (.inl h)
  obtain ⟨x,hx,y,hy,dx,dy,ip⟩ := k.resolve_left leaf
  push Not at leaf
  have := leaf x
  have := leaf y
  have := one_le_deg hx
  have := one_le_deg hy
  exact .inr (.inl (he.low_pair ten a c m (by omega) hx hy ip (by omega)))

#print axioms Prior.low_cases
end PA757.Review.Psi
