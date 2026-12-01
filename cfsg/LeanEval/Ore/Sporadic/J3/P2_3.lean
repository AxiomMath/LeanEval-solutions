module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl2D
public import LeanEval.Ore.Sporadic.J3.Cl3D
public import LeanEval.Ore.Sporadic.J3.Cl2F
public import LeanEval.Ore.Sporadic.J3.Cl3F

/-!
# J3: kernel-checked non-conjugacy of class representatives (pair R2, R3)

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
theorem trans2_3 : regCnt LJ (PTSJ 0) (PARJ 0) (LABJ 0) 20520 (r32 (POSJ 1)) (PTSJ 1) (PARJ 1) (LABJ 1) 2448 (rT T2) (rT T3) 0 1 1 1 = 0 := by
  decide +kernel

/-- The class representatives `R2` and `R3` are not conjugate in `J3`. -/
theorem nc2_3 : ¬ IsConj R2 R3 :=
  J3_notConj (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab2 tab3 (by norm_num) iter2 idx2 trans2_3

end CertificateChecks.KernelSpor.J3CGlue
