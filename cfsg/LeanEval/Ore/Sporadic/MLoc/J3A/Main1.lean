module

public import LeanEval.Ore.Sporadic.MLoc.J3A.CkDefs
public import LeanEval.Ore.Sporadic.MLoc.J3A.JWord

/-!
# J3A: `kmJ k = wordElt (imgW k)`
-/

public section

set_option maxRecDepth 1000000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.J3A

open CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three CFSG.KD.BrFi24 CFSG.KS.Mat3
  CertificateChecks.KernelSpor.Fi24Rels CFSG.HardMathSupport.Dickson.I271.TabMThreeA

theorem nch_vals : nch 2 = 4 ∧ nch 3 = 5 ∧ nch 4 = 6 ∧ nch 5 = 6 ∧ nch 6 = 6 ∧ nch 7 = 7 ∧ nch 8 = 8 ∧
    nch 9 = 8 ∧ nch 10 = 7 ∧ nch 11 = 8 ∧ nch 12 = 8 := by decide +kernel

theorem len_chainW (j : ℕ) (h1 : 2 ≤ j) (h2 : j < 13) : (chainW j).length ≤ 24 * nch j := by
  interval_cases j <;> decide +kernel

theorem RS_nch (j : ℕ) (h1 : 2 ≤ j) (h2 : j < 13) : RS j (nch j) = ONE := by
  have hpos : nch j ≠ 0 := by
    interval_cases j <;> decide +kernel
  unfold RS
  rw [if_neg hpos, if_pos le_rfl]

end CFSG.LeanEval.Ore.J3A
