module

public import LeanEval.Ore.Sporadic.Co1.Cls.D047
import CFSG.Certificates.Kernel.Common.Harness

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co1S.C047

open CFSG.Sporadic.Co1Schreier CFSG.HardMathSupport.Dickson.I271.TabCo1 CFSG.KC.Co1B CFSG.KC.Co1F2
  CFSG.KC.M1F2

theorem ch0_0 : Nat.beq (lvlCnt4 n (tlP r.pk n) T0 T1 T2 base conds 0 0 30) 12369 = true := by
  quickRfl

theorem ch0_1 : Nat.beq (lvlCnt4 n (tlP r.pk n) T0 T1 T2 base conds 0 30 29) 12067 = true := by
  quickRfl

theorem ch0_2 : Nat.beq (lvlCnt4 n (tlP r.pk n) T0 T1 T2 base conds 0 59 29) 11925 = true := by
  quickRfl

end CFSG.LeanEval.Ore.Co1S.C047
