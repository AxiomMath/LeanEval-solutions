module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MLoc.BigPair.W119.All

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W119

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord

set_option maxRecDepth 100000

theorem plOK : planOK (words pp) cp.CH 64 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK pp = true := by quickRfl

theorem kOK : ∀ k < 64, chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T (words pp) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W119.cp 64

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl

theorem w119_eq : wordLin l0 = wordLin r0 ∧ wordLin l1 ≠ wordLin r1 ∧ wordLin l2 ≠ wordLin r2 := by
  refine ⟨?_, item_ne loOK hS plOK kOK 3 (by decide) (by decide),
    item_ne loOK hS plOK kOK 4 (by decide) (by decide)⟩
  apply eq_of_three
  intro x hx
  have h := item_cong loOK hS plOK kOK x (by change _ < 5; omega) (by
    interval_cases x <;> decide)
  have hw : cp.IT[x]! % 4 = x := by
    interval_cases x <;> decide
  have hp : pp.getD x ([], []) = (l0, r0) := by
    interval_cases x <;> rfl
  rwa [hw, hp] at h

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W119
