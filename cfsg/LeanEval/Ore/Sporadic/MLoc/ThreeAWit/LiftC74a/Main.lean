module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74a.V0.Main
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74a.V1.Main
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74a.V2.Main

/-! Monster-side certificate of `LiftC74a`: `⁅x, z⁆^23 = ζ^1` as dense words (gen_mon2.py). -/

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74a

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord

set_option maxRecDepth 100000

/-- the dense words of `⁅x, z⁆^23` and `ζ^1` agree -/
theorem eqW : wordLin (pp.getD 0 ([], [])).1 = wordLin (pp.getD 0 ([], [])).2 := by
  have e : pp.getD 0 ([], []) = (l0, r0) := by
    simp only [pp, List.cons_append, List.nil_append, List.getD_cons_zero]
  rw [e]
  apply eq_of_three
  intro x hx
  interval_cases x
  · exact V0.item
  · exact V1.item
  · exact V2.item

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74a
