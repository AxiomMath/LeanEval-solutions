module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
meta import CFSG.Certificates.Kernel.BabyMonster.TwinRank
public import LeanEval.Ore.Sporadic.B.P3A.Data53

/-! Rank certificate data for `ZB - 1` (computed at elaboration time). -/

#kc_eval CFSG.KC.BM.P3A PrkZB CFSG.KC.BM.Twin.rank 4370 0 0 ZB 1 1
#kc_eval CFSG.KC.BM.P3A RrkZB CFSG.KC.BM.Twin.polyMul 4370 0 0 PrkZB ZB 1 1
