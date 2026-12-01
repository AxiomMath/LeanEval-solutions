module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
meta import CFSG.Certificates.Kernel.BabyMonster.TwinRank
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data0
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data1
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data2
import LeanEval.Ore.Sporadic.B.P7K.RkID

#kc_eval CFSG.KC.BM.P7R R7 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.SevenLocal.s3 fi CFSG.KC.BM.SevenLocal.u2 fi CFSG.KC.BM.SevenLocal.u2 CFSG.KC.BM.SevenLocal.f
#kc_eval CFSG.KC.BM.P7R S7 CFSG.KC.BM.Twin.prod 4370 0 0 R7 R7
#kc_eval CFSG.KC.BM.P7R Prk7 CFSG.KC.BM.Twin.rank 4370 0 0 S7 1 1
#kc_eval CFSG.KC.BM.P7R Rrk7 CFSG.KC.BM.Twin.polyMul 4370 0 0 Prk7 S7 1 1
