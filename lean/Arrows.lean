module

public import ArrowSeven

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Any orientation of three pairs contains a directed path on all three points.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H : System α} {u v w : α} {M L : ℕ}

theorem Low.noArrowPath (hl : Low α M L) (he : Earlier α M) (ha : Allowed H)
    (hc : CutFree H) (hm : H.card ≤ M) (hn : H.card ≤ L) (hu : U H ≤ 5)
    (du : deg H u = 1) (dv : deg H v = 1) (dw : deg H w = 1)
    (suv : SepLeaves H u v) (suw : SepLeaves H u w) (svw : SepLeaves H v w)
    (auv : Arrow H u v) (avw : Arrow H v w) : False := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := auv.path avw ha dv suv suw svw
  exact h.impossible hl he ha hc hm hn hu du dv dw suv suw svw

theorem Low.noArrows (hl : Low α M (M+1)) (he : Earlier α M) (ha : Allowed H)
    (hc : CutFree H) (hm : H.card + 4 ≤ M) (hu : U H ≤ 5)
    (du : deg H u = 1) (dv : deg H v = 1) (dw : deg H w = 1)
    (suv : SepLeaves H u v) (suw : SepLeaves H u w) (svw : SepLeaves H v w)
    (auv : Arrow H u v ∨ Arrow H v u) (auw : Arrow H u w ∨ Arrow H w u)
    (avw : Arrow H v w ∨ Arrow H w v) : False := by
  have h1 : H.card ≤ M := by omega
  have h2 : H.card ≤ M+1 := by omega
  rcases auv with uv|vu
  · rcases avw with vw|wv
    · exact hl.noArrowPath he ha hc h1 h2 hu du dv dw suv suw svw uv vw
    rcases auw with uw|wu
    · exact hl.noArrowPath he ha hc h1 h2 hu du dw dv suw suv svw.symm uw wv
    · exact hl.noArrowPath he ha hc h1 h2 hu dw du dv suw.symm svw.symm suv wu uv
  · rcases auw with uw|wu
    · exact hl.noArrowPath he ha hc h1 h2 hu dv du dw suv.symm svw suw vu uw
    rcases avw with vw|wv
    · exact hl.noArrowPath he ha hc h1 h2 hu dv dw du svw suv.symm suw.symm vw wu
    · exact hl.noArrowPath he ha hc h1 h2 hu dw dv du svw.symm suw.symm suv.symm wv vu

end PA757
