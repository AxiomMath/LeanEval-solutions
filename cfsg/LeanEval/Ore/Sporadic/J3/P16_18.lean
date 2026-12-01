module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl16D
public import LeanEval.Ore.Sporadic.J3.Cl18D
public import LeanEval.Ore.Sporadic.J3.Cl16F
public import LeanEval.Ore.Sporadic.J3.Cl18F

/-!
# J3: kernel-checked non-conjugacy of class representatives (pair R16, R18)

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
theorem trans16_18 : regCnt LJ (PTSJ 0) (PARJ 0) (LABJ 0) 20520 (r32 (POSJ 1)) (PTSJ 1) (PARJ 1) (LABJ 1) 2448 (rT T16) (rT T18) 0 1 1 1 = 0 := by
  decide +kernel

/-- The class representatives `R16` and `R18` are not conjugate in `J3`. -/
theorem nc16_18 : ¬ IsConj R16 R18 :=
  J3_notConj (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab16 tab18 (by norm_num) iter16 idx16 trans16_18

end CertificateChecks.KernelSpor.J3CGlue
