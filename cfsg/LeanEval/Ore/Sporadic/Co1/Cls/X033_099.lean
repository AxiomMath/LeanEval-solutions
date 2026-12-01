module

public import LeanEval.Ore.Sporadic.Co1.Cls.D033
public import LeanEval.Ore.Sporadic.Co1.Cls.D099
public import LeanEval.Ore.Sporadic.Co1.Transport2
import CFSG.Certificates.Kernel.Common.Harness

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co1S.X033_099

open CertificateChecks.KernelCo1B CFSG.KC.Co1BBound

@[expose] def conds : List (List Nat × Nat) := [([3, 7, 11], 0), ([0, 1, 4, 9, 10, 11], 3), ([0, 7, 8], 3), ([5, 6, 8, 10], 3)]
@[expose] def base : Nat := 13872573

theorem hbm : memK Bound17591.XB base = true := by quickRfl
theorem hbg : (conds.all fun c => Nat.beq (typK Bound17591.XB
    (combQ C033.n C033.T0 C033.T1 C033.T2 c.1 0 base)) c.2) = true := by quickRfl
theorem hz : Nat.beq (cntTabK (fun y => conds.all fun c => Nat.beq (typK Bound17591.XB
    (combQ C099.n C099.T0 C099.T1 C099.T2 c.1 0 y)) c.2)
    CertificateChecks.KernelCo1B.CV.F 0 117) 0 = true := by quickRfl

theorem nc : ¬ IsConj C033.r.g C099.r.g := by
  have ha := C033.hT
  have hb := C099.hT
  simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
  exact not_conj_of_reach C033.r.mrep C099.r.mrep (cs_pack _ _) (tlP_length _ _)
    (cs_pack _ _) (tlP_length _ _) ha.1.1 ha.1.2 ha.2 hb.1.1 hb.1.2 hb.2 conds
    (by decide) (by decide) base hbm hbg (Nat.eq_of_beq_eq_true hz)

end CFSG.LeanEval.Ore.Co1S.X033_099
