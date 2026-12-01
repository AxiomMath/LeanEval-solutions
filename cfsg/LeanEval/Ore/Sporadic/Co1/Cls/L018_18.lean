module

public import LeanEval.Ore.Sporadic.Co1.Cls.D018
import CFSG.Certificates.Kernel.Common.Harness

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co1S.C018

open CFSG.Sporadic.Co1Schreier CFSG.HardMathSupport.Dickson.I271.TabCo1 CFSG.KC.Co1B CFSG.KC.Co1F2
  CFSG.KC.M1F2

theorem ch13_2 : Nat.beq (lvlCnt n (tlP r.pk n) T0 T1 T2 base conds 13 59 29) 1 = true := by
  quickRfl

theorem ch13_3 : Nat.beq (lvlCnt n (tlP r.pk n) T0 T1 T2 base conds 13 88 29) 0 = true := by
  quickRfl

theorem ch14_0 : Nat.beq (lvlCnt n (tlP r.pk n) T0 T1 T2 base conds 14 0 30) 0 = true := by
  quickRfl

end CFSG.LeanEval.Ore.Co1S.C018
