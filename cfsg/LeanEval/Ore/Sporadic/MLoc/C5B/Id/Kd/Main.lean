module

public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.All

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord

set_option maxRecDepth 100000

theorem plOK : planOK (words pp) cp.CH 2139 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK pp = true := by quickRfl

theorem kOK : ∀ k < 2139, chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T (words pp) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd.cp 2139

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl

theorem eqW (t : ℕ) (ht : t < 76) (hne : t ∉ ([12, 17, 26, 30, 45, 50] : List ℕ)) :
    wordLin (pp.getD t ([], [])).1 = wordLin (pp.getD t ([], [])).2 := by
  apply eq_of_three
  intro x hx
  have h := item_cong loOK hS plOK kOK (t + 76 * x) (by
    change _ < 228; omega) (by interval_cases t <;> interval_cases x <;> first | decide | exact absurd (by decide) hne)
  have hw : cp.IT[t + 76 * x]! % 4 = x := by
    interval_cases t <;> interval_cases x <;> first | decide | exact absurd (by decide) hne
  have hp : pp.getD (t + 76 * x) ([], []) = pp.getD t ([], []) := by
    interval_cases t <;> interval_cases x <;> first | rfl | exact absurd (by decide) hne
  rwa [hw, hp] at h

theorem kdc5_eq : wordLin (pp.getD 0 ([], [])).1 = wordLin (pp.getD 0 ([], [])).2 ∧ wordLin (pp.getD 1 ([], [])).1 = wordLin (pp.getD 1 ([], [])).2 ∧ wordLin (pp.getD 2 ([], [])).1 = wordLin (pp.getD 2 ([], [])).2 ∧ wordLin (pp.getD 3 ([], [])).1 = wordLin (pp.getD 3 ([], [])).2 ∧ wordLin (pp.getD 4 ([], [])).1 = wordLin (pp.getD 4 ([], [])).2 ∧ wordLin (pp.getD 5 ([], [])).1 = wordLin (pp.getD 5 ([], [])).2 ∧ wordLin (pp.getD 6 ([], [])).1 = wordLin (pp.getD 6 ([], [])).2 ∧ wordLin (pp.getD 7 ([], [])).1 = wordLin (pp.getD 7 ([], [])).2 ∧ wordLin (pp.getD 8 ([], [])).1 = wordLin (pp.getD 8 ([], [])).2 ∧ wordLin (pp.getD 9 ([], [])).1 = wordLin (pp.getD 9 ([], [])).2 ∧ wordLin (pp.getD 10 ([], [])).1 = wordLin (pp.getD 10 ([], [])).2 ∧ wordLin (pp.getD 11 ([], [])).1 = wordLin (pp.getD 11 ([], [])).2 ∧ wordLin (pp.getD 12 ([], [])).1 ≠ wordLin (pp.getD 12 ([], [])).2 ∧ wordLin (pp.getD 13 ([], [])).1 = wordLin (pp.getD 13 ([], [])).2 ∧ wordLin (pp.getD 14 ([], [])).1 = wordLin (pp.getD 14 ([], [])).2 ∧ wordLin (pp.getD 15 ([], [])).1 = wordLin (pp.getD 15 ([], [])).2 ∧ wordLin (pp.getD 16 ([], [])).1 = wordLin (pp.getD 16 ([], [])).2 ∧ wordLin (pp.getD 17 ([], [])).1 ≠ wordLin (pp.getD 17 ([], [])).2 ∧ wordLin (pp.getD 18 ([], [])).1 = wordLin (pp.getD 18 ([], [])).2 ∧ wordLin (pp.getD 19 ([], [])).1 = wordLin (pp.getD 19 ([], [])).2 ∧ wordLin (pp.getD 20 ([], [])).1 = wordLin (pp.getD 20 ([], [])).2 ∧ wordLin (pp.getD 21 ([], [])).1 = wordLin (pp.getD 21 ([], [])).2 ∧ wordLin (pp.getD 22 ([], [])).1 = wordLin (pp.getD 22 ([], [])).2 ∧ wordLin (pp.getD 23 ([], [])).1 = wordLin (pp.getD 23 ([], [])).2 ∧ wordLin (pp.getD 24 ([], [])).1 = wordLin (pp.getD 24 ([], [])).2 ∧ wordLin (pp.getD 25 ([], [])).1 = wordLin (pp.getD 25 ([], [])).2 ∧ wordLin (pp.getD 26 ([], [])).1 ≠ wordLin (pp.getD 26 ([], [])).2 ∧ wordLin (pp.getD 27 ([], [])).1 = wordLin (pp.getD 27 ([], [])).2 ∧ wordLin (pp.getD 28 ([], [])).1 = wordLin (pp.getD 28 ([], [])).2 ∧ wordLin (pp.getD 29 ([], [])).1 = wordLin (pp.getD 29 ([], [])).2 ∧ wordLin (pp.getD 30 ([], [])).1 ≠ wordLin (pp.getD 30 ([], [])).2 ∧ wordLin (pp.getD 31 ([], [])).1 = wordLin (pp.getD 31 ([], [])).2 ∧ wordLin (pp.getD 32 ([], [])).1 = wordLin (pp.getD 32 ([], [])).2 ∧ wordLin (pp.getD 33 ([], [])).1 = wordLin (pp.getD 33 ([], [])).2 ∧ wordLin (pp.getD 34 ([], [])).1 = wordLin (pp.getD 34 ([], [])).2 ∧ wordLin (pp.getD 35 ([], [])).1 = wordLin (pp.getD 35 ([], [])).2 ∧ wordLin (pp.getD 36 ([], [])).1 = wordLin (pp.getD 36 ([], [])).2 ∧ wordLin (pp.getD 37 ([], [])).1 = wordLin (pp.getD 37 ([], [])).2 ∧ wordLin (pp.getD 38 ([], [])).1 = wordLin (pp.getD 38 ([], [])).2 ∧ wordLin (pp.getD 39 ([], [])).1 = wordLin (pp.getD 39 ([], [])).2 ∧ wordLin (pp.getD 40 ([], [])).1 = wordLin (pp.getD 40 ([], [])).2 ∧ wordLin (pp.getD 41 ([], [])).1 = wordLin (pp.getD 41 ([], [])).2 ∧ wordLin (pp.getD 42 ([], [])).1 = wordLin (pp.getD 42 ([], [])).2 ∧ wordLin (pp.getD 43 ([], [])).1 = wordLin (pp.getD 43 ([], [])).2 ∧ wordLin (pp.getD 44 ([], [])).1 = wordLin (pp.getD 44 ([], [])).2 ∧ wordLin (pp.getD 45 ([], [])).1 ≠ wordLin (pp.getD 45 ([], [])).2 ∧ wordLin (pp.getD 46 ([], [])).1 = wordLin (pp.getD 46 ([], [])).2 ∧ wordLin (pp.getD 47 ([], [])).1 = wordLin (pp.getD 47 ([], [])).2 ∧ wordLin (pp.getD 48 ([], [])).1 = wordLin (pp.getD 48 ([], [])).2 ∧ wordLin (pp.getD 49 ([], [])).1 = wordLin (pp.getD 49 ([], [])).2 ∧ wordLin (pp.getD 50 ([], [])).1 ≠ wordLin (pp.getD 50 ([], [])).2 ∧ wordLin (pp.getD 51 ([], [])).1 = wordLin (pp.getD 51 ([], [])).2 ∧ wordLin (pp.getD 52 ([], [])).1 = wordLin (pp.getD 52 ([], [])).2 ∧ wordLin (pp.getD 53 ([], [])).1 = wordLin (pp.getD 53 ([], [])).2 ∧ wordLin (pp.getD 54 ([], [])).1 = wordLin (pp.getD 54 ([], [])).2 ∧ wordLin (pp.getD 55 ([], [])).1 = wordLin (pp.getD 55 ([], [])).2 ∧ wordLin (pp.getD 56 ([], [])).1 = wordLin (pp.getD 56 ([], [])).2 ∧ wordLin (pp.getD 57 ([], [])).1 = wordLin (pp.getD 57 ([], [])).2 ∧ wordLin (pp.getD 58 ([], [])).1 = wordLin (pp.getD 58 ([], [])).2 ∧ wordLin (pp.getD 59 ([], [])).1 = wordLin (pp.getD 59 ([], [])).2 ∧ wordLin (pp.getD 60 ([], [])).1 = wordLin (pp.getD 60 ([], [])).2 ∧ wordLin (pp.getD 61 ([], [])).1 = wordLin (pp.getD 61 ([], [])).2 ∧ wordLin (pp.getD 62 ([], [])).1 = wordLin (pp.getD 62 ([], [])).2 ∧ wordLin (pp.getD 63 ([], [])).1 = wordLin (pp.getD 63 ([], [])).2 ∧ wordLin (pp.getD 64 ([], [])).1 = wordLin (pp.getD 64 ([], [])).2 ∧ wordLin (pp.getD 65 ([], [])).1 = wordLin (pp.getD 65 ([], [])).2 ∧ wordLin (pp.getD 66 ([], [])).1 = wordLin (pp.getD 66 ([], [])).2 ∧ wordLin (pp.getD 67 ([], [])).1 = wordLin (pp.getD 67 ([], [])).2 ∧ wordLin (pp.getD 68 ([], [])).1 = wordLin (pp.getD 68 ([], [])).2 ∧ wordLin (pp.getD 69 ([], [])).1 = wordLin (pp.getD 69 ([], [])).2 ∧ wordLin (pp.getD 70 ([], [])).1 = wordLin (pp.getD 70 ([], [])).2 ∧ wordLin (pp.getD 71 ([], [])).1 = wordLin (pp.getD 71 ([], [])).2 ∧ wordLin (pp.getD 72 ([], [])).1 = wordLin (pp.getD 72 ([], [])).2 ∧ wordLin (pp.getD 73 ([], [])).1 = wordLin (pp.getD 73 ([], [])).2 ∧ wordLin (pp.getD 74 ([], [])).1 = wordLin (pp.getD 74 ([], [])).2 ∧ wordLin (pp.getD 75 ([], [])).1 = wordLin (pp.getD 75 ([], [])).2 :=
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
    item_ne loOK hS plOK kOK 12 (by decide) (by decide),
    eqW 13 (by decide) (by decide),
    eqW 14 (by decide) (by decide),
    eqW 15 (by decide) (by decide),
    eqW 16 (by decide) (by decide),
    item_ne loOK hS plOK kOK 17 (by decide) (by decide),
    eqW 18 (by decide) (by decide),
    eqW 19 (by decide) (by decide),
    eqW 20 (by decide) (by decide),
    eqW 21 (by decide) (by decide),
    eqW 22 (by decide) (by decide),
    eqW 23 (by decide) (by decide),
    eqW 24 (by decide) (by decide),
    eqW 25 (by decide) (by decide),
    item_ne loOK hS plOK kOK 26 (by decide) (by decide),
    eqW 27 (by decide) (by decide),
    eqW 28 (by decide) (by decide),
    eqW 29 (by decide) (by decide),
    item_ne loOK hS plOK kOK 30 (by decide) (by decide),
    eqW 31 (by decide) (by decide),
    eqW 32 (by decide) (by decide),
    eqW 33 (by decide) (by decide),
    eqW 34 (by decide) (by decide),
    eqW 35 (by decide) (by decide),
    eqW 36 (by decide) (by decide),
    eqW 37 (by decide) (by decide),
    eqW 38 (by decide) (by decide),
    eqW 39 (by decide) (by decide),
    eqW 40 (by decide) (by decide),
    eqW 41 (by decide) (by decide),
    eqW 42 (by decide) (by decide),
    eqW 43 (by decide) (by decide),
    eqW 44 (by decide) (by decide),
    item_ne loOK hS plOK kOK 45 (by decide) (by decide),
    eqW 46 (by decide) (by decide),
    eqW 47 (by decide) (by decide),
    eqW 48 (by decide) (by decide),
    eqW 49 (by decide) (by decide),
    item_ne loOK hS plOK kOK 50 (by decide) (by decide),
    eqW 51 (by decide) (by decide),
    eqW 52 (by decide) (by decide),
    eqW 53 (by decide) (by decide),
    eqW 54 (by decide) (by decide),
    eqW 55 (by decide) (by decide),
    eqW 56 (by decide) (by decide),
    eqW 57 (by decide) (by decide),
    eqW 58 (by decide) (by decide),
    eqW 59 (by decide) (by decide),
    eqW 60 (by decide) (by decide),
    eqW 61 (by decide) (by decide),
    eqW 62 (by decide) (by decide),
    eqW 63 (by decide) (by decide),
    eqW 64 (by decide) (by decide),
    eqW 65 (by decide) (by decide),
    eqW 66 (by decide) (by decide),
    eqW 67 (by decide) (by decide),
    eqW 68 (by decide) (by decide),
    eqW 69 (by decide) (by decide),
    eqW 70 (by decide) (by decide),
    eqW 71 (by decide) (by decide),
    eqW 72 (by decide) (by decide),
    eqW 73 (by decide) (by decide),
    eqW 74 (by decide) (by decide),
    eqW 75 (by decide) (by decide)⟩

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.Id.Kd
