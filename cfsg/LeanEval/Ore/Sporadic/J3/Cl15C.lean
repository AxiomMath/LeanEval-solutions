module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl15D

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem iter15 : iterN (rT T15) 1 0 = 1 := by
  decide +kernel

theorem idx15 : allN 2448 (fun j => Nat.beq ((r32 (POSJ 1)) (hd (walkK LJ (PARJ 1) (LABJ 1) j (List.cons 1 List.nil)))) j) = true := by
  decide +kernel

theorem cnt15 : regCnt LJ (PTSJ 0) (PARJ 0) (LABJ 0) 20520 (r32 (POSJ 1)) (PTSJ 1) (PARJ 1) (LABJ 1) 2448 (rT T15) (rT T15) 0 1 1 1 = 30 := by
  decide +kernel

theorem ne15 : Nat.beq (rT T15 0) 0 = false := by
  decide +kernel

theorem ord1_15 : allN 20520 (fun x => Nat.beq (iterN (rT T15) 5 x) x) = true := by
  decide +kernel

theorem ord2_15 : allN (5 - 1) (fun m => !(Nat.beq (iterN (rT T15) (m + 1) 0) 0)) = true := by
  decide +kernel

end CertificateChecks.KernelSpor.J3CGlue
