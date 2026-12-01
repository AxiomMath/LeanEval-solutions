module

public import LeanEval.Ore.Sporadic.MWord.TriLemma
public import Certificates.Kernel.KDense.Y443.Base
public import LeanEval.Ore.Sporadic.M3B.IdQg.All

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense.Y443 CFSG.LeanEval.Ore.MWord CFSG.LeanEval.Ore.M3B CFSG.YGroups.Y443

set_option maxRecDepth 100000
-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 0

theorem plOK : planOK (words pp) cp.CH 2484 cp.IT = true := by quickRfl

theorem loOK : pairsLetterOK pp = true := by quickRfl

theorem kOK : ∀ k < 2484, chunkOK CFSG.KD.KDF.F CFSG.KD.KDT.T (words pp) cp.S (cp.CH k) = true := by
  kd_all CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg.cp 2484

theorem hS : ∀ x < 3, cp.S x = CFSG.KD.KDF.I x := by
  intro x hx
  interval_cases x <;> rfl

theorem pp_eq : pp = gramPairs ++ gramPairs ++ gramPairs := rfl

theorem pl_len : gramPairs.length = 276 := by decide +kernel

theorem pp_getD (t x : ℕ) (ht : t < 276) (hx : x < 3) :
    pp.getD (t + 276 * x) ([], []) = gramPairs.getD t ([], []) := by
  rw [pp_eq]
  have := CFSG.LeanEval.Ore.MWord.getD_tri gramPairs ([], []) t x (by rw [pl_len]; exact ht) hx
  rwa [pl_len] at this

theorem pp_getD0 (t : ℕ) (ht : t < 276) : pp.getD t ([], []) = gramPairs.getD t ([], []) := by
  have := pp_getD t 0 ht (by omega)
  simpa using this

theorem eqW (t : ℕ) (ht : t < 276) :
    wordLin (pp.getD t ([], [])).1 = wordLin (pp.getD t ([], [])).2 := by
  apply eq_of_three
  intro x hx
  have h := item_cong loOK hS plOK kOK (t + 276 * x) (by
    change _ < 828; omega) (by interval_cases t <;> interval_cases x <;> decide)
  have hw : cp.IT[t + 276 * x]! % 4 = x := by
    interval_cases t <;> interval_cases x <;> decide
  have hp : pp.getD (t + 276 * x) ([], []) = pp.getD t ([], []) := by
    rw [pp_getD t x ht hx, pp_getD0 t ht]
  rwa [hw, hp] at h

theorem conjQg_all (t : ℕ) (ht : t < 276) :
    wordLin (gramPairs.getD t ([], [])).1 = wordLin (gramPairs.getD t ([], [])).2 := by
  have := eqW t ht
  rwa [pp_getD0 t ht] at this

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQg
