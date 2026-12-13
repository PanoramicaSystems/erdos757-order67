import RestoreTip
/- All direct reversals from components of sizes eight and ten, in either order.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {A B H K L R D : sys} {s t : Mini} {f g : ℕ → ℝ} {k l m n : ℕ}
  {u v w i j a b p q x y z : ℝ} {e r I : link} {d : ℝ → ℕ}

theorem direct_model (res : Residual20 K) (sub : R ⊆ K) (lost : verts K \ verts R = {a,v})
    (dv : deg K v = 1) (h : FiveSides R A B (remark K R 0) z e r) (sp : Spans A B r)
    (eq : linkDemands K R = FiveList z e r) (left : RowPair A) (right : RowPair B)
    (sizes : EightTen A B) : Shown direct20List K := by
  obtain ⟨s,t,f,g,c⟩ := readBoth left right sizes
  have sol := tip_solution res sub lost dv h eq sizes
  obtain ⟨q,hq,qb⟩ := on_right h sp
  obtain ⟨y,ya,x,xb,rr⟩ := sp
  have yr : y ∈ r := by rw [rr];simp
  have xr : x ∈ r := by rw [rr];simp
  have dz := (deg_mono h.sides.sub _).trans (h.lm z h.hz h.pos)
  have dy := (deg_mono h.sides.sub _).trans (h.lm y (h.swap.sub yr) (h.swap.mark yr))
  have dx := (deg_mono h.sides.rev.sub _).trans (h.lm x (h.swap.sub xr) (h.swap.mark xr))
  have dq := (deg_mono h.sides.rev.sub _).trans (h.lm q (h.sub hq) (h.mark hq))
  have ha := h.swap.onA yr hq qb
  have hb := (h.onB hq xr).symm
  obtain ⟨k,hk,sk,rfl⟩ := c.left.hub h.za dz ya dy ha
  obtain ⟨l,hl,sl,rfl⟩ := c.right.hub xb dx qb dq hb
  obtain ⟨o,ho,so,oy⟩ := c.left.poor sk ya dy ha
  obtain ⟨u,w,uw,ee⟩ := Finset.card_eq_two.mp h.he
  obtain ⟨m,hm,um⟩ := c.name a v sk sl
    (on_either h xr xb (show u ∈ e by rw [ee];simp))
  obtain ⟨n,hn,wn⟩ := c.name a v sk sl
    (on_either h xr xb (show w ∈ e by rw [ee];simp))
  have mn : m ≠ n := fun h => uw (by rw [← um,← wn,h])
  refine ⟨direct20Grid s t k l o m n,List.mem_flatMap.mpr
    ⟨_,c.mem,List.mem_flatMap.mpr ⟨_,hk,List.mem_flatMap.mpr ⟨_,hl,List.mem_flatMap.mpr
      ⟨_,ho,List.mem_map.mpr ⟨_,mem_picks hm hn mn,rfl⟩⟩⟩⟩⟩,combine s.n f g a v,?_⟩
  simp only [direct20Grid,build_cons,build_append,put_cons,put_empty,unit_set,combine_u,combine_v,
    c.fst a v sk,c.fst a v so,c.snd a v sl,um,wn,oy,c.old,c.right_old,h.sides.union]
  rw [ee,rr] at sol
  exact sol

#print axioms direct_model
end PA757.Review.Tables
