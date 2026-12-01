module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl10D
public import LeanEval.Ore.Sporadic.J3.Cl11D
public import LeanEval.Ore.Sporadic.J3.Cl10F
public import LeanEval.Ore.Sporadic.J3.Cl11F

/-!
# J3: kernel-checked non-conjugacy of class representatives (pair R10, R11)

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
theorem trans10_11 : regCnt LJ (PTSJ 0) (PARJ 0) (LABJ 0) 20520 (r32 (POSJ 1)) (PTSJ 1) (PARJ 1) (LABJ 1) 2448 (rT T10) (rT T11) 0 1 1 1 = 0 := by
  decide +kernel

/-- The class representatives `R10` and `R11` are not conjugate in `J3`. -/
theorem nc10_11 : ¬ IsConj R10 R11 :=
  J3_notConj (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab10 tab11 (by norm_num) iter10 idx10 trans10_11

end CertificateChecks.KernelSpor.J3CGlue
