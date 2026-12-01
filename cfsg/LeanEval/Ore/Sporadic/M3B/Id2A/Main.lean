module

public import LeanEval.Ore.Sporadic.MWord.TriLemma
public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.M3B.Id2A.All

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Id2A

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord 

set_option maxRecDepth 100000
-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 0

theorem plOK : planOK (words pp) cp.CH 30 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK pp = true := by quickRfl

theorem kOK : ∀ k < 30, chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T (words pp) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Id2A.cp 30

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl


theorem eqW (t : ℕ) (ht : t < 1) :
    wordLin (pp.getD t ([], [])).1 = wordLin (pp.getD t ([], [])).2 := by
  apply eq_of_three
  intro x hx
  have h := item_cong loOK hS plOK kOK (t + 1 * x) (by
    change _ < 3; omega) (by interval_cases t <;> interval_cases x <;> decide)
  have hw : cp.IT[t + 1 * x]! % 4 = x := by
    interval_cases t <;> interval_cases x <;> decide
  have hp : pp.getD (t + 1 * x) ([], []) = pp.getD t ([], []) := by
    interval_cases t <;> interval_cases x <;> rfl
  rwa [hw, hp] at h

theorem id2a_eq : wordLin (pp.getD 0 ([], [])).1 = wordLin (pp.getD 0 ([], [])).2 :=
  eqW 0 (by decide)

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Id2A
