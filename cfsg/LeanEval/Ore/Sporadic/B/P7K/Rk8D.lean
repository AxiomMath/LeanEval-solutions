module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
meta import CFSG.Certificates.Kernel.BabyMonster.TwinRank
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data0
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data1
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data2
import LeanEval.Ore.Sporadic.B.P7K.RkID

#kc_eval CFSG.KC.BM.P7R R8 CFSG.KC.BM.Twin.prod 4370 0 0 u2i fi CFSG.KC.BM.SevenLocal.u2 CFSG.KC.BM.SevenLocal.f CFSG.KC.BM.SevenLocal.u2 CFSG.KC.BM.SevenLocal.f CFSG.KC.BM.SevenLocal.s3
#kc_eval CFSG.KC.BM.P7R S8 CFSG.KC.BM.Twin.prod 4370 0 0 R8 R8
#kc_eval CFSG.KC.BM.P7R Prk8 CFSG.KC.BM.Twin.rank 4370 0 0 S8 1 1
#kc_eval CFSG.KC.BM.P7R Rrk8 CFSG.KC.BM.Twin.polyMul 4370 0 0 Prk8 S8 1 1
