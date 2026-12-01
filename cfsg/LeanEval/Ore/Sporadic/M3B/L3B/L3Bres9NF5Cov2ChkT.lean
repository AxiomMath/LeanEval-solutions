module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Cov2Dat

/-!
# Kernel checks for the `T`'s of the pair `(repA (kOf 2), repD 2)`
-/

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3

theorem c2_T : ∀ j < c2Tls.length, TCert (mkM 12 12 c2A * mkM 12 12 c2D) (c2Twl.getD j [])
    (c2Tls.getD j []) (c2Zls.getD j []) (c2Wls.getD j []) := by
  decide +kernel

end CFSG.LeanEval.Ore.M
