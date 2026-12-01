module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.All

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord

set_option maxRecDepth 100000

theorem plOK : planOK (words pp) cp.CH 1470 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK pp = true := by quickRfl

theorem kOK : ∀ k < 1470, chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T (words pp) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.cp 1470

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl

/-- the dense words of `⁅x, z⁆^17` and `ζ^1` agree -/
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

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a
