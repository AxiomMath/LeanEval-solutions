module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MLoc.CgW.P19x1.All

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.CgW.P19x1

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord

set_option maxRecDepth 100000

theorem plOK : planOK (words pp) cp.CH 271 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK pp = true := by quickRfl

theorem kOK : ∀ k < 271, chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T (words pp) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.CgW.P19x1.cp 271

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl

theorem eqW (t : ℕ) (ht : t < 2) :
    wordLin (pp.getD t ([], [])).1 = wordLin (pp.getD t ([], [])).2 := by
  apply eq_of_three
  intro x hx
  have h := item_cong loOK hS plOK kOK (t + 2 * x) (by
    change _ < 9; omega) (by interval_cases t <;> interval_cases x <;> decide)
  have hw : cp.IT[t + 2 * x]! % 4 = x := by
    interval_cases t <;> interval_cases x <;> decide
  have hp : pp.getD (t + 2 * x) ([], []) = pp.getD t ([], []) := by
    interval_cases t <;> interval_cases x <;> rfl
  rwa [hw, hp] at h

theorem P19x1_eq : wordLin (pp.getD 0 ([], [])).1 = wordLin (pp.getD 0 ([], [])).2 ∧ wordLin (pp.getD 1 ([], [])).1 = wordLin (pp.getD 1 ([], [])).2 ∧ wordLin (pp.getD 6 ([], [])).1 ≠ wordLin (pp.getD 6 ([], [])).2 ∧ wordLin (pp.getD 7 ([], [])).1 ≠ wordLin (pp.getD 7 ([], [])).2 ∧ wordLin (pp.getD 8 ([], [])).1 ≠ wordLin (pp.getD 8 ([], [])).2 :=
  ⟨eqW 0 (by decide),
    eqW 1 (by decide),
    item_ne loOK hS plOK kOK 6 (by decide) (by decide),
    item_ne loOK hS plOK kOK 7 (by decide) (by decide),
    item_ne loOK hS plOK kOK 8 (by decide) (by decide)⟩

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.CgW.P19x1
