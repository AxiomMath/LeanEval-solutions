module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MLoc.BigPair.W68.N.All

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.N

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord

set_option maxRecDepth 100000

theorem plOK : planOK (words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.ppN) cp.CH 152 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.ppN = true := by quickRfl

theorem kOK : ∀ k < 152, chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T (words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.ppN) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.N.cp 152

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl

theorem ne34 : wordLin CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.l1 ≠ wordLin CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.r1 :=
  item_ne loOK hS plOK kOK 3 (by decide) (by decide)

theorem ne4 : wordLin CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.l2 ≠ wordLin CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.r2 :=
  item_ne loOK hS plOK kOK 4 (by decide) (by decide)

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.N
