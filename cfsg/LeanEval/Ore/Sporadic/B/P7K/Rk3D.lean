module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
meta import CFSG.Certificates.Kernel.BabyMonster.TwinRank
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data0
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data1
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data2
import LeanEval.Ore.Sporadic.B.P7K.RkID

#kc_eval CFSG.KC.BM.P7R R3 CFSG.KC.BM.Twin.prod 4370 0 0 u2i CFSG.KC.BM.SevenLocal.u1 CFSG.KC.BM.SevenLocal.s4 u1i CFSG.KC.BM.SevenLocal.f u1i CFSG.KC.BM.SevenLocal.s4
#kc_eval CFSG.KC.BM.P7R Prk3 CFSG.KC.BM.Twin.rank 4370 0 0 R3 1 1
#kc_eval CFSG.KC.BM.P7R Rrk3 CFSG.KC.BM.Twin.polyMul 4370 0 0 Prk3 R3 1 1
