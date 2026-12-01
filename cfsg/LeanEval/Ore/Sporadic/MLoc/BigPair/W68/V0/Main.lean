module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MLoc.BigPair.W68.V0.E0
public import LeanEval.Ore.Sporadic.MLoc.BigPair.W68.V0.E1
public import LeanEval.Ore.Sporadic.MLoc.BigPair.W68.V0.E2
public import LeanEval.Ore.Sporadic.MLoc.BigPair.W68.V0.E3
public import LeanEval.Ore.Sporadic.MLoc.BigPair.W68.V0.E4

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.V0

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord

set_option maxRecDepth 100000

theorem plOK : planOK (words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.pp0) cp.CH 265 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.pp0 = true := by quickRfl

theorem kOK : ∀ k < 265, chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T (words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.pp0) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.V0.cp 265

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl

theorem item : (∀ g ∈ CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.l0, g.validB = true) ∧ (∀ g ∈ CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.r0, g.validB = true) ∧
    Cong5D (Native.evalWord CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.l0 (wit 0)) (Native.evalWord CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.r0 (wit 0)) := by
  have h := item_cong loOK hS plOK kOK 0 (by change _ < 3; decide) (by decide)
  have hw : cp.IT[0]! % 4 = 0 := by decide
  have e : CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.pp0.getD 0 ([], []) = (CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.l0, CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.r0) := by
    simp only [CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.pp0, List.getD_cons_zero, List.getD_cons_succ]
  rw [hw, e] at h
  exact h

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W68.V0
