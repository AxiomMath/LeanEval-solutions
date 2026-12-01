module

public import LeanEval.Ore.Sporadic.MWord.TriLemma
public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.M3B.IdHq.All

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdHq

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord CFSG.LeanEval.Ore.M3B CFSG.YGroups.Y443

set_option maxRecDepth 100000
-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 0

theorem plOK : planOK (words pp) cp.CH 531 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK pp = true := by quickRfl

theorem kOK : ∀ k < 531, chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T (words pp) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdHq.cp 531

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl


theorem eqW (t : ℕ) (ht : t < 4) :
    wordLin (pp.getD t ([], [])).1 = wordLin (pp.getD t ([], [])).2 := by
  apply eq_of_three
  intro x hx
  have h := item_cong loOK hS plOK kOK (t + 4 * x) (by
    change _ < 12; omega) (by interval_cases t <;> interval_cases x <;> decide)
  have hw : cp.IT[t + 4 * x]! % 4 = x := by
    interval_cases t <;> interval_cases x <;> decide
  have hp : pp.getD (t + 4 * x) ([], []) = pp.getD t ([], []) := by
    interval_cases t <;> interval_cases x <;> rfl
  rwa [hw, hp] at h

theorem conjHq_eq : wordLin (pp.getD 0 ([], [])).1 = wordLin (pp.getD 0 ([], [])).2 ∧ wordLin (pp.getD 1 ([], [])).1 = wordLin (pp.getD 1 ([], [])).2 ∧ wordLin (pp.getD 2 ([], [])).1 = wordLin (pp.getD 2 ([], [])).2 ∧ wordLin (pp.getD 3 ([], [])).1 = wordLin (pp.getD 3 ([], [])).2 :=
  ⟨eqW 0 (by decide),
    eqW 1 (by decide),
    eqW 2 (by decide),
    eqW 3 (by decide)⟩

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdHq
