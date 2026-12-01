module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl18D

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem iter18 : iterN (rT T18) 1 0 = 8 := by
  decide +kernel

theorem idx18 : allN 2448 (fun j => Nat.beq ((rT TI18) (hd (walkK LJ (PARJ 1) (LABJ 1) j (List.cons 8 List.nil)))) j) = true := by
  decide +kernel

theorem cnt18 : regCnt LJ (PTSJ 0) (PARJ 0) (LABJ 0) 20520 (rT TI18) (PTSJ 1) (PARJ 1) (LABJ 1) 2448 (rT T18) (rT T18) 0 1 8 1 = 1080 := by
  decide +kernel

theorem ne18 : Nat.beq (rT T18 0) 0 = false := by
  decide +kernel

theorem ord1_18 : allN 20520 (fun x => Nat.beq (iterN (rT T18) 3 x) x) = true := by
  decide +kernel

theorem ord2_18 : allN (3 - 1) (fun m => !(Nat.beq (iterN (rT T18) (m + 1) 0) 0)) = true := by
  decide +kernel

end CertificateChecks.KernelSpor.J3CGlue
