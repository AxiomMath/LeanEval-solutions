module

public import LeanEval.Ore.Sporadic.Co1.Cls.D044
public import LeanEval.Ore.Sporadic.Co1.Cls.D086
public import LeanEval.Ore.Sporadic.Co1.Transport2
import CFSG.Certificates.Kernel.Common.Harness

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co1S.X044_086

open CertificateChecks.KernelCo1B CFSG.KC.Co1BBound

@[expose] def conds : List (List Nat × Nat) := [([0, 2, 4, 5, 8, 9, 10, 12, 17], 2), ([6, 15], 2), ([4, 9], 3), ([7, 15], 3), ([0, 1, 5, 11, 12, 13, 15, 16, 17], 2)]
@[expose] def base : Nat := 7942956

theorem hbm : memK Bound17591.XB base = true := by quickRfl
theorem hbg : (conds.all fun c => Nat.beq (typK Bound17591.XB
    (combQ C044.n C044.T0 C044.T1 C044.T2 c.1 0 base)) c.2) = true := by quickRfl
theorem hz : Nat.beq (cntTabK (fun y => conds.all fun c => Nat.beq (typK Bound17591.XB
    (combQ C086.n C086.T0 C086.T1 C086.T2 c.1 0 y)) c.2)
    CertificateChecks.KernelCo1B.CV.F 0 117) 0 = true := by quickRfl

theorem nc : ¬ IsConj C044.r.g C086.r.g := by
  have ha := C044.hT
  have hb := C086.hT
  simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
  exact not_conj_of_reach C044.r.mrep C086.r.mrep (cs_pack _ _) (tlP_length _ _)
    (cs_pack _ _) (tlP_length _ _) ha.1.1 ha.1.2 ha.2 hb.1.1 hb.1.2 hb.2 conds
    (by decide) (by decide) base hbm hbg (Nat.eq_of_beq_eq_true hz)

end CFSG.LeanEval.Ore.Co1S.X044_086
