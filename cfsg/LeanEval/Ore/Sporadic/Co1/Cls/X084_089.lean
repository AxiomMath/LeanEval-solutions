module

public import LeanEval.Ore.Sporadic.Co1.Cls.D084
public import LeanEval.Ore.Sporadic.Co1.Cls.D089
public import LeanEval.Ore.Sporadic.Co1.Transport2
import CFSG.Certificates.Kernel.Common.Harness

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co1S.X084_089

open CertificateChecks.KernelCo1B CFSG.KC.Co1BBound

@[expose] def conds : List (List Nat × Nat) := [([5, 22], 3), ([12, 23], 3), ([15, 29], 3), ([3, 21], 3), ([5, 6, 9, 26], 2), ([37, 38], 3), ([7, 8, 10, 14], 3), ([7, 15, 28], 3), ([6, 16, 25], 3), ([2, 12, 22, 34], 2)]
@[expose] def base : Nat := 3820785

theorem hbm : memK Bound17591.XB base = true := by quickRfl
theorem hbg : (conds.all fun c => Nat.beq (typK Bound17591.XB
    (combQ C084.n C084.T0 C084.T1 C084.T2 c.1 0 base)) c.2) = true := by quickRfl
theorem hz : Nat.beq (cntTabK (fun y => conds.all fun c => Nat.beq (typK Bound17591.XB
    (combQ C089.n C089.T0 C089.T1 C089.T2 c.1 0 y)) c.2)
    CertificateChecks.KernelCo1B.CV.F 0 117) 0 = true := by quickRfl

theorem nc : ¬ IsConj C084.r.g C089.r.g := by
  have ha := C084.hT
  have hb := C089.hT
  simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
  exact not_conj_of_reach C084.r.mrep C089.r.mrep (cs_pack _ _) (tlP_length _ _)
    (cs_pack _ _) (tlP_length _ _) ha.1.1 ha.1.2 ha.2 hb.1.1 hb.1.2 hb.2 conds
    (by decide) (by decide) base hbm hbg (Nat.eq_of_beq_eq_true hz)

end CFSG.LeanEval.Ore.Co1S.X084_089
