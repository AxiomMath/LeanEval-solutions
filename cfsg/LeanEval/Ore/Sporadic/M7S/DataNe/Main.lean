module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MWord.TabX.BaseX
public import LeanEval.Ore.Sporadic.M7S.DataNe.All

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M7S.DataNe

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense.Y443

set_option maxRecDepth 100000

theorem plOK : planOK (words pp) cp.CH 17 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK pp = true := by quickRfl

theorem kOK : ∀ k < 17, chunkOK CFSG.KD.KDF.F CFSG.KD.KDTX.T2 (words pp) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.M7S.DataNe.cp 17

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl

theorem s75ne_ne : wordLin (pp.getD 0 ([], [])).1 ≠ wordLin (pp.getD 0 ([], [])).2 ∧ wordLin (pp.getD 1 ([], [])).1 ≠ wordLin (pp.getD 1 ([], [])).2 :=
  ⟨CFSG.LeanEval.Ore.MWord.TabX.item_ne2 loOK hS plOK kOK 0 (by decide) (by decide),
    CFSG.LeanEval.Ore.MWord.TabX.item_ne2 loOK hS plOK kOK 1 (by decide) (by decide)⟩

end CFSG.Applications.LeanEval.Ore.Sporadic.M7S.DataNe
