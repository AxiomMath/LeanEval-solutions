module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd7.All

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd7

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord

set_option maxRecDepth 100000

theorem plOK : planOK (words pp) cp.CH 135 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK pp = true := by quickRfl

theorem kOK : ∀ k < 135, chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T (words pp) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd7.cp 135

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl

theorem eqW (t : ℕ) (ht : t < 1) (hne : t ∉ ([] : List ℕ)) :
    wordLin (pp.getD t ([], [])).1 = wordLin (pp.getD t ([], [])).2 := by
  apply eq_of_three
  intro x hx
  have h := item_cong loOK hS plOK kOK (t + 1 * x) (by
    change _ < 3; omega) (by interval_cases t <;> interval_cases x <;> first | decide | exact absurd (by decide) hne)
  have hw : cp.IT[t + 1 * x]! % 4 = x := by
    interval_cases t <;> interval_cases x <;> first | decide | exact absurd (by decide) hne
  have hp : pp.getD (t + 1 * x) ([], []) = pp.getD t ([], []) := by
    interval_cases t <;> interval_cases x <;> first | rfl | exact absurd (by decide) hne
  rwa [hw, hp] at h

theorem kd7_eq : wordLin (pp.getD 0 ([], [])).1 = wordLin (pp.getD 0 ([], [])).2 :=
  eqW 0 (by decide) (by decide)

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Kd7
