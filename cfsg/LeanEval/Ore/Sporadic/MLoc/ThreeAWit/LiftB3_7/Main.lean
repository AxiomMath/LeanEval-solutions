module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_7.All

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_7

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord

set_option maxRecDepth 100000

theorem plOK : planOK (words pp) cp.CH 108 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK pp = true := by quickRfl

theorem kOK : ∀ k < 108, chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T (words pp) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_7.cp 108

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl

/-- the dense word of `(pairsOf y)^3` is the identity -/
theorem eqW : wordLin (pp.getD 0 ([], [])).1 = wordLin (pp.getD 0 ([], [])).2 := by
  apply eq_of_three
  intro x hx
  have h := item_cong loOK hS plOK kOK (0 + 1 * x) (by
    change _ < 3; omega) (by interval_cases x <;> decide)
  have hw : cp.IT[0 + 1 * x]! % 4 = x := by
    interval_cases x <;> decide
  have hp : pp.getD (0 + 1 * x) ([], []) = pp.getD 0 ([], []) := by
    interval_cases x <;> rfl
  rwa [hw, hp] at h

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_7
