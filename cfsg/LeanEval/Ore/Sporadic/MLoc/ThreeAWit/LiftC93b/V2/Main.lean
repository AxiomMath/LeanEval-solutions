module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E0
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E1
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E2
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E3
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E4
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E5
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E6
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E7
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E8
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E9
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E10
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E11
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E12
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E13
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E14
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E15
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E16
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E17
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E18
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E19
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E20
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E21
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E22
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E23
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E24
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E25
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E26
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E27
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E28
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.E29

/-! the identity item of `LiftC93b` at start vector `2` -/

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord

set_option maxRecDepth 100000

theorem plOK : planOK (words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.pp2) cp.CH 1791 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.pp2 = true := by quickRfl

theorem kOK : ∀ k < 1791, chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T (words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.pp2) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2.cp 1791

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl

/-- `⁅x, z⁆^35` and `ζ^2` agree (mod 5, dense model) on the start vector `2` -/
theorem item : (∀ g ∈ CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.l0, g.validB = true) ∧ (∀ g ∈ CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.r0, g.validB = true) ∧
    Cong5D (Native.evalWord CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.l0 (wit 2)) (Native.evalWord CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.r0 (wit 2)) := by
  have h := item_cong loOK hS plOK kOK 2 (by change _ < 3; decide) (by decide)
  have hw : cp.IT[2]! % 4 = 2 := by decide
  have e : CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.pp2.getD 2 ([], []) = (CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.l0, CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.r0) := by
    simp only [CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.pp2, List.getD_cons_zero, List.getD_cons_succ]
  rw [hw, e] at h
  exact h

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.V2
