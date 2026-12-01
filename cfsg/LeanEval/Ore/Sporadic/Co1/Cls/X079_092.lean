module

public import LeanEval.Ore.Sporadic.Co1.Cls.D079
public import LeanEval.Ore.Sporadic.Co1.Cls.D092
public import LeanEval.Ore.Sporadic.Co1.Transport2
import CFSG.Certificates.Kernel.Common.Harness

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co1S.X079_092

open CertificateChecks.KernelCo1B CFSG.KC.Co1BBound

@[expose] def conds : List (List Nat × Nat) := [([4, 20], 3), ([4, 6, 9, 17], 2), ([2, 17], 3), ([0, 1, 5, 18], 3), ([1, 2, 3, 4, 8, 11, 12, 13, 15, 16, 19], 3), ([18, 22], 3), ([1, 4, 5, 9, 13, 15], 2)]
@[expose] def base : Nat := 15724355

theorem hbm : memK Bound17591.XB base = true := by quickRfl
theorem hbg : (conds.all fun c => Nat.beq (typK Bound17591.XB
    (combQ C079.n C079.T0 C079.T1 C079.T2 c.1 0 base)) c.2) = true := by quickRfl
theorem hz : Nat.beq (cntTabK (fun y => conds.all fun c => Nat.beq (typK Bound17591.XB
    (combQ C092.n C092.T0 C092.T1 C092.T2 c.1 0 y)) c.2)
    CertificateChecks.KernelCo1B.CV.F 0 117) 0 = true := by quickRfl

theorem nc : ¬ IsConj C079.r.g C092.r.g := by
  have ha := C079.hT
  have hb := C092.hT
  simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
  exact not_conj_of_reach C079.r.mrep C092.r.mrep (cs_pack _ _) (tlP_length _ _)
    (cs_pack _ _) (tlP_length _ _) ha.1.1 ha.1.2 ha.2 hb.1.1 hb.1.2 hb.2 conds
    (by decide) (by decide) base hbm hbg (Nat.eq_of_beq_eq_true hz)

end CFSG.LeanEval.Ore.Co1S.X079_092
