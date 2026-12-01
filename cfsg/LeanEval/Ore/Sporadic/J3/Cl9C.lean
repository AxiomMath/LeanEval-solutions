module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl9D

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem iter9 : iterN (rT T9) 1 0 = 1 := by
  decide +kernel

theorem idx9 : allN 2448 (fun j => Nat.beq ((r32 (POSJ 1)) (hd (walkK LJ (PARJ 1) (LABJ 1) j (List.cons 1 List.nil)))) j) = true := by
  decide +kernel

theorem cnt9 : regCnt LJ (PTSJ 0) (PARJ 0) (LABJ 0) 20520 (r32 (POSJ 1)) (PTSJ 1) (PARJ 1) (LABJ 1) 2448 (rT T9) (rT T9) 0 1 1 1 = 27 := by
  decide +kernel

theorem ne9 : Nat.beq (rT T9 0) 0 = false := by
  decide +kernel

theorem ord1_9 : allN 20520 (fun x => Nat.beq (iterN (rT T9) 9 x) x) = true := by
  decide +kernel

theorem ord2_9 : allN (9 - 1) (fun m => !(Nat.beq (iterN (rT T9) (m + 1) 0) 0)) = true := by
  decide +kernel

end CertificateChecks.KernelSpor.J3CGlue
