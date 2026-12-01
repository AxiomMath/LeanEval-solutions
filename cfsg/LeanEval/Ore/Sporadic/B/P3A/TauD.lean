module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
meta import CFSG.Certificates.Kernel.BabyMonster.TwinRank
public import LeanEval.Ore.Sporadic.B.P3A.S0D

/-! Product and rank certificate data for the involution `τ = v50 = reg 34` (computed at elaboration time). -/

#kc_eval CFSG.KC.BM.P3A TauS0 CFSG.KC.BM.Twin.prod 4370 0 0 v50 S0
#kc_eval CFSG.KC.BM.P3A TauC CFSG.KC.BM.Twin.prod 4370 0 0 v50 v142
#kc_eval CFSG.KC.BM.P3A TauD CFSG.KC.BM.Twin.prod 4370 0 0 v50 v168
#kc_eval CFSG.KC.BM.P3A PrkTau CFSG.KC.BM.Twin.rank 4370 0 0 v50 1 1
#kc_eval CFSG.KC.BM.P3A RrkTau CFSG.KC.BM.Twin.polyMul 4370 0 0 PrkTau v50 1 1
