module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl5D
public import LeanEval.Ore.Sporadic.J3.Cl6D
public import LeanEval.Ore.Sporadic.J3.Cl5F
public import LeanEval.Ore.Sporadic.J3.Cl6F

/-!
# J3: kernel-checked non-conjugacy of class representatives (pair R5, R6)

Part of the class-counting certificate for Ore's conjecture for the Higman–Janko–McKay group `J3`
(ATLAS p. 82). Each `trans`/`nc` pair is a `decide +kernel` evaluation of a regular-pair count
showing two chosen class representatives are not conjugate (via `J3_notConj`); they are
assembled in `J3/Main.lean`.
-/

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

/-- Regular-pair count certifying that the corresponding representatives are not conjugate. -/
theorem trans5_6 : regCnt LJ (PTSJ 0) (PARJ 0) (LABJ 0) 20520 (r32 (POSJ 1)) (PTSJ 1) (PARJ 1) (LABJ 1) 2448 (rT T5) (rT T6) 0 1 1 1 = 0 := by
  decide +kernel

/-- The class representatives `R5` and `R6` are not conjugate in `J3`. -/
theorem nc5_6 : ¬ IsConj R5 R6 :=
  J3_notConj (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab5 tab6 (by norm_num) iter5 idx5 trans5_6

end CertificateChecks.KernelSpor.J3CGlue
