module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MWord.TabX.BaseX
public import LeanEval.Ore.Sporadic.M7S.Data.All

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord

set_option maxRecDepth 100000

theorem plOK : planOK (words pp) cp.CH 291 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK pp = true := by quickRfl

theorem kOK : ∀ k < 291, chunkOK CFSG.KD.KDF.F CFSG.KD.KDTX.T2 (words pp) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data.cp 291

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl

theorem eqW (t : ℕ) (ht : t < 8) :
    wordLin (pp.getD t ([], [])).1 = wordLin (pp.getD t ([], [])).2 := by
  apply eq_of_three
  intro x hx
  have h := CFSG.LeanEval.Ore.MWord.TabX.item_cong2 loOK hS plOK kOK (t + 8 * x) (by
    change _ < 24; omega) (by interval_cases t <;> interval_cases x <;> decide)
  have hw : cp.IT[t + 8 * x]! % 4 = x := by
    interval_cases t <;> interval_cases x <;> decide
  have hp : pp.getD (t + 8 * x) ([], []) = pp.getD t ([], []) := by
    interval_cases t <;> interval_cases x <;> rfl
  rwa [hw, hp] at h

theorem s75_eq : wordLin (pp.getD 0 ([], [])).1 = wordLin (pp.getD 0 ([], [])).2 ∧ wordLin (pp.getD 1 ([], [])).1 = wordLin (pp.getD 1 ([], [])).2 ∧ wordLin (pp.getD 2 ([], [])).1 = wordLin (pp.getD 2 ([], [])).2 ∧ wordLin (pp.getD 3 ([], [])).1 = wordLin (pp.getD 3 ([], [])).2 ∧ wordLin (pp.getD 4 ([], [])).1 = wordLin (pp.getD 4 ([], [])).2 ∧ wordLin (pp.getD 5 ([], [])).1 = wordLin (pp.getD 5 ([], [])).2 ∧ wordLin (pp.getD 6 ([], [])).1 = wordLin (pp.getD 6 ([], [])).2 ∧ wordLin (pp.getD 7 ([], [])).1 = wordLin (pp.getD 7 ([], [])).2 :=
  ⟨eqW 0 (by decide),
    eqW 1 (by decide),
    eqW 2 (by decide),
    eqW 3 (by decide),
    eqW 4 (by decide),
    eqW 5 (by decide),
    eqW 6 (by decide),
    eqW 7 (by decide)⟩

end CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data
