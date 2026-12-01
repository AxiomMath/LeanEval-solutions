module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdWR1.All

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdWR1

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord

set_option maxRecDepth 100000

theorem plOK : planOK (words pp) cp.CH 777 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK pp = true := by quickRfl

theorem kOK : ∀ k < 777, chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T (words pp) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdWR1.cp 777

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl

theorem eqW (t : ℕ) (ht : t < 29) (hne : t ∉ ([] : List ℕ)) :
    wordLin (pp.getD t ([], [])).1 = wordLin (pp.getD t ([], [])).2 := by
  apply eq_of_three
  intro x hx
  have h := item_cong loOK hS plOK kOK (t + 29 * x) (by
    change _ < 87; omega) (by interval_cases t <;> interval_cases x <;> first | decide | exact absurd (by decide) hne)
  have hw : cp.IT[t + 29 * x]! % 4 = x := by
    interval_cases t <;> interval_cases x <;> first | decide | exact absurd (by decide) hne
  have hp : pp.getD (t + 29 * x) ([], []) = pp.getD t ([], []) := by
    interval_cases t <;> interval_cases x <;> first | rfl | exact absurd (by decide) hne
  rwa [hw, hp] at h

theorem kdwr1_eq : wordLin (pp.getD 0 ([], [])).1 = wordLin (pp.getD 0 ([], [])).2 ∧ wordLin (pp.getD 1 ([], [])).1 = wordLin (pp.getD 1 ([], [])).2 ∧ wordLin (pp.getD 2 ([], [])).1 = wordLin (pp.getD 2 ([], [])).2 ∧ wordLin (pp.getD 3 ([], [])).1 = wordLin (pp.getD 3 ([], [])).2 ∧ wordLin (pp.getD 4 ([], [])).1 = wordLin (pp.getD 4 ([], [])).2 ∧ wordLin (pp.getD 5 ([], [])).1 = wordLin (pp.getD 5 ([], [])).2 ∧ wordLin (pp.getD 6 ([], [])).1 = wordLin (pp.getD 6 ([], [])).2 ∧ wordLin (pp.getD 7 ([], [])).1 = wordLin (pp.getD 7 ([], [])).2 ∧ wordLin (pp.getD 8 ([], [])).1 = wordLin (pp.getD 8 ([], [])).2 ∧ wordLin (pp.getD 9 ([], [])).1 = wordLin (pp.getD 9 ([], [])).2 ∧ wordLin (pp.getD 10 ([], [])).1 = wordLin (pp.getD 10 ([], [])).2 ∧ wordLin (pp.getD 11 ([], [])).1 = wordLin (pp.getD 11 ([], [])).2 ∧ wordLin (pp.getD 12 ([], [])).1 = wordLin (pp.getD 12 ([], [])).2 ∧ wordLin (pp.getD 13 ([], [])).1 = wordLin (pp.getD 13 ([], [])).2 ∧ wordLin (pp.getD 14 ([], [])).1 = wordLin (pp.getD 14 ([], [])).2 ∧ wordLin (pp.getD 15 ([], [])).1 = wordLin (pp.getD 15 ([], [])).2 ∧ wordLin (pp.getD 16 ([], [])).1 = wordLin (pp.getD 16 ([], [])).2 ∧ wordLin (pp.getD 17 ([], [])).1 = wordLin (pp.getD 17 ([], [])).2 ∧ wordLin (pp.getD 18 ([], [])).1 = wordLin (pp.getD 18 ([], [])).2 ∧ wordLin (pp.getD 19 ([], [])).1 = wordLin (pp.getD 19 ([], [])).2 ∧ wordLin (pp.getD 20 ([], [])).1 = wordLin (pp.getD 20 ([], [])).2 ∧ wordLin (pp.getD 21 ([], [])).1 = wordLin (pp.getD 21 ([], [])).2 ∧ wordLin (pp.getD 22 ([], [])).1 = wordLin (pp.getD 22 ([], [])).2 ∧ wordLin (pp.getD 23 ([], [])).1 = wordLin (pp.getD 23 ([], [])).2 ∧ wordLin (pp.getD 24 ([], [])).1 = wordLin (pp.getD 24 ([], [])).2 ∧ wordLin (pp.getD 25 ([], [])).1 = wordLin (pp.getD 25 ([], [])).2 ∧ wordLin (pp.getD 26 ([], [])).1 = wordLin (pp.getD 26 ([], [])).2 ∧ wordLin (pp.getD 27 ([], [])).1 = wordLin (pp.getD 27 ([], [])).2 ∧ wordLin (pp.getD 28 ([], [])).1 = wordLin (pp.getD 28 ([], [])).2 :=
  ⟨eqW 0 (by decide) (by decide),
    eqW 1 (by decide) (by decide),
    eqW 2 (by decide) (by decide),
    eqW 3 (by decide) (by decide),
    eqW 4 (by decide) (by decide),
    eqW 5 (by decide) (by decide),
    eqW 6 (by decide) (by decide),
    eqW 7 (by decide) (by decide),
    eqW 8 (by decide) (by decide),
    eqW 9 (by decide) (by decide),
    eqW 10 (by decide) (by decide),
    eqW 11 (by decide) (by decide),
    eqW 12 (by decide) (by decide),
    eqW 13 (by decide) (by decide),
    eqW 14 (by decide) (by decide),
    eqW 15 (by decide) (by decide),
    eqW 16 (by decide) (by decide),
    eqW 17 (by decide) (by decide),
    eqW 18 (by decide) (by decide),
    eqW 19 (by decide) (by decide),
    eqW 20 (by decide) (by decide),
    eqW 21 (by decide) (by decide),
    eqW 22 (by decide) (by decide),
    eqW 23 (by decide) (by decide),
    eqW 24 (by decide) (by decide),
    eqW 25 (by decide) (by decide),
    eqW 26 (by decide) (by decide),
    eqW 27 (by decide) (by decide),
    eqW 28 (by decide) (by decide)⟩

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.KdWR1
