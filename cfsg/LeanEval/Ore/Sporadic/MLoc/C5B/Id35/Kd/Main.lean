module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id35.Kd.All

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id35.Kd

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord

set_option maxRecDepth 100000

theorem plOK : planOK (words pp) cp.CH 177 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK pp = true := by quickRfl

theorem kOK : ∀ k < 177, chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T (words pp) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id35.Kd.cp 177

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl

theorem eqW (t : ℕ) (ht : t < 6) (hne : t ∉ ([] : List ℕ)) :
    wordLin (pp.getD t ([], [])).1 = wordLin (pp.getD t ([], [])).2 := by
  apply eq_of_three
  intro x hx
  have h := item_cong loOK hS plOK kOK (t + 6 * x) (by
    change _ < 18; omega) (by interval_cases t <;> interval_cases x <;> first | decide | exact absurd (by decide) hne)
  have hw : cp.IT[t + 6 * x]! % 4 = x := by
    interval_cases t <;> interval_cases x <;> first | decide | exact absurd (by decide) hne
  have hp : pp.getD (t + 6 * x) ([], []) = pp.getD t ([], []) := by
    interval_cases t <;> interval_cases x <;> first | rfl | exact absurd (by decide) hne
  rwa [hw, hp] at h

theorem kd35_eq : wordLin (pp.getD 0 ([], [])).1 = wordLin (pp.getD 0 ([], [])).2 ∧ wordLin (pp.getD 1 ([], [])).1 = wordLin (pp.getD 1 ([], [])).2 ∧ wordLin (pp.getD 2 ([], [])).1 = wordLin (pp.getD 2 ([], [])).2 ∧ wordLin (pp.getD 3 ([], [])).1 = wordLin (pp.getD 3 ([], [])).2 ∧ wordLin (pp.getD 4 ([], [])).1 = wordLin (pp.getD 4 ([], [])).2 ∧ wordLin (pp.getD 5 ([], [])).1 = wordLin (pp.getD 5 ([], [])).2 :=
  ⟨eqW 0 (by decide) (by decide),
    eqW 1 (by decide) (by decide),
    eqW 2 (by decide) (by decide),
    eqW 3 (by decide) (by decide),
    eqW 4 (by decide) (by decide),
    eqW 5 (by decide) (by decide)⟩

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id35.Kd
