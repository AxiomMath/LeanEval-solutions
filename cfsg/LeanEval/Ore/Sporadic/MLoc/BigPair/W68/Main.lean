module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MLoc.BigPair.W68.V0.Main
public import LeanEval.Ore.Sporadic.MLoc.BigPair.W68.V1.Main
public import LeanEval.Ore.Sporadic.MLoc.BigPair.W68.V2.Main
public import LeanEval.Ore.Sporadic.MLoc.BigPair.W68.N.Main

/-! Kernel-checked certificate: `x^68 = 1`, `x^34 ≠ 1`, `x^4 ≠ 1` for the dense word `x = wx`. -/

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord

set_option maxRecDepth 100000

theorem eq68 : wordLin l0 = wordLin r0 := by
  apply eq_of_three
  intro x hx
  interval_cases x
  · exact V0.item
  · exact V1.item
  · exact V2.item

theorem w68 : wordLin l0 = wordLin r0 ∧ wordLin l1 ≠ wordLin r1 ∧ wordLin l2 ≠ wordLin r2 :=
  ⟨eq68, N.ne34, N.ne4⟩

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68
