module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Cov2Dat

/-!
# Kernel checks for the pair `(repA (kOf 2), repD 2)`
-/

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3

theorem c2_letA : letterOk wA1 := by decide +kernel
theorem c2_letD : letterOk wD4 := by decide +kernel
theorem c2_hAc : cMat (mkM 12 12 c2A) = Wc wA1 := by decide +kernel
theorem c2_hDc : cMat (mkM 12 12 c2D) = Wc wD4 := by decide +kernel
theorem c2_D4 : mkM 12 12 c2D * mkM 12 12 c2D * mkM 12 12 c2D * mkM 12 12 c2D = 1 := by
  decide +kernel
theorem c2_D2 : mkM 12 12 c2D * mkM 12 12 c2D ≠ 1 := by decide +kernel
theorem c2_D1 : mkM 12 12 c2D ≠ 1 := by decide +kernel
theorem c2_M : PairCertM (mkM 12 12 c2A) (mkM 12 12 c2D) (mkM 12 12 c2B3) (mkM 12 12 c2B2)
    (mkM 12 12 c2E3) (mkM 12 12 c2E2) (mkM 12 12 c2F2) (mkM 12 12 c2F3) (mkM 12 12 c2G2)
    (mkM 12 12 c2G3) (mkM 12 12 c2Ub) (mkM 2 12 c2Cm) := by
  decide +kernel
theorem c2_rows : ∀ i < 9, RowOk2 (mkM 2 12 c2Cm) (mkM 12 12 c2A * mkM 12 12 c2D - 1)
      (PkMᵀ * ((mkM 12 12 c2B3 * tbM * (mkM 12 12 c2B3 * mkM 12 12 c2A)ᵀ) +
        (mkM 12 12 c2B3 * tbM * (mkM 12 12 c2B3 * mkM 12 12 c2A)ᵀ)ᵀ) * PkM)
      c2Tls c2tabj c2tabv i := by
  decide +kernel

end CFSG.LeanEval.Ore.M
