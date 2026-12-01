module

public import LeanEval.Ore.Lie.G2.Three.ModelDefs

public section

namespace CFSG.LeanEval.Ore.G2S

open CFSG.RankThree.PartTwo.Census.Carrier.G2Three

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem stabk_0 : ∀ i < 702, imgf 0 i < 702 ∧
    vecOf (VL.getD (imgf 0 i) []) =
      Matrix.vecMul (vecOf (VL.getD i [])) (dec14 (M2L.getD 0 [])) := by
  decide +kernel

end CFSG.LeanEval.Ore.G2S
