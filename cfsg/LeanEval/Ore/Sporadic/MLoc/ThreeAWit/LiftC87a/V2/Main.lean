module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E0
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E1
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E2
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E3
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E4
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E5
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E6
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E7
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E8
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E9
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E10
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E11
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E12
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E13
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E14
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E15
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.E16

/-! the identity item of `LiftC87a` at start vector `2` -/

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord

set_option maxRecDepth 100000

theorem plOK : planOK (words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.pp2) cp.CH 995 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.pp2 = true := by quickRfl

theorem kOK : ∀ k < 995, chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T (words CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.pp2) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2.cp 995

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl

/-- `⁅x, z⁆^29` and `ζ^1` agree (mod 5, dense model) on the start vector `2` -/
theorem item : (∀ g ∈ CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.l0, g.validB = true) ∧ (∀ g ∈ CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.r0, g.validB = true) ∧
    Cong5D (Native.evalWord CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.l0 (wit 2)) (Native.evalWord CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.r0 (wit 2)) := by
  have h := item_cong loOK hS plOK kOK 2 (by change _ < 3; decide) (by decide)
  have hw : cp.IT[2]! % 4 = 2 := by decide
  have e : CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.pp2.getD 2 ([], []) = (CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.l0, CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.r0) := by
    simp only [CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.pp2, List.getD_cons_zero, List.getD_cons_succ]
  rw [hw, e] at h
  exact h

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.V2
