import S1Data

/-! Only a four-edge side need be tested, since the general reduction
already gives the two side orders. -/
namespace Review757.S1
open OpenProblemsLab.HY
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

lemma sides_sizes : (verts left.toFinset).card = 7 ∧ (verts right.toFinset).card = 10 := by
  decide +kernel

lemma only_rim : ∀ A ∈ H.powersetCard 4, (verts A).card = 7 →
    (verts (H \ A)).card = 10 → A = left.toFinset := by decide +kernel

end Review757.S1
