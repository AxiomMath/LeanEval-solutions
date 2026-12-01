module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
meta import CFSG.Certificates.Kernel.BabyMonster.TwinRank
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data0
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data1
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data2
import LeanEval.Ore.Sporadic.B.P7K.RkID

#kc_eval CFSG.KC.BM.P7R R10 CFSG.KC.BM.Twin.prod 4370 0 0 u2i fi u2i CFSG.KC.BM.SevenLocal.u1 CFSG.KC.BM.SevenLocal.s4 CFSG.KC.BM.SevenLocal.f
#kc_eval CFSG.KC.BM.P7R S10 CFSG.KC.BM.Twin.prod 4370 0 0 R10 R10
#kc_eval CFSG.KC.BM.P7R T10 CFSG.KC.BM.Twin.prod 4370 0 0 S10 S10
#kc_eval CFSG.KC.BM.P7R Prk10 CFSG.KC.BM.Twin.rank 4370 0 0 T10 1 1
#kc_eval CFSG.KC.BM.P7R Rrk10 CFSG.KC.BM.Twin.polyMul 4370 0 0 Prk10 T10 1 1
