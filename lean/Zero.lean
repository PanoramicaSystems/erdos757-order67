module

public import Low
public import CornerCut
public import ColdCross
public import ColdStar

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Closure of the small-potential induction under the outer induction hypothesis.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] [Infinite α] {M L : ℕ}

theorem Earlier.zeroStep (he : Earlier α M) : ZeroStep α M := by
  intro L H hl ht ha hc hL hm hp hu x dx
  obtain ⟨F,e,f,g,cut⟩ := hp.cut_of_leaf ha.inA hu dx
  have core := cut.cold hl he ha hc hu hL hm
  have leaves := core.anchor_leaf hl he ht
  obtain ⟨w,a,p,b,q,c,r,hs,ho,hr⟩ := core.spokes he leaves (core.apart he leaves)
  have star : ColdStar F (del F {w}) (remark H F 0) M L w a p b q c r :=
    ⟨core,leaves,hs,ho,hr,rfl⟩
  exact star.impossible he hl ht

theorem Earlier.low_complete (he : Earlier α M) : Low α M (M+1) :=
  he.low he.zeroStep

theorem Earlier.tools_complete (he : Earlier α M) : SmallTools α M (M+1) :=
  Low.smallTools he.low_complete he

end PA757
