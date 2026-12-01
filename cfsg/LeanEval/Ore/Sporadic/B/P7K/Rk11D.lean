module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
meta import CFSG.Certificates.Kernel.BabyMonster.TwinRank
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data0
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data1
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data2
import LeanEval.Ore.Sporadic.B.P7K.RkID

#kc_eval CFSG.KC.BM.P7R R11 CFSG.KC.BM.Twin.prod 4370 0 0 u2i CFSG.KC.BM.SevenLocal.u1 fi CFSG.KC.BM.SevenLocal.s3 u2i
#kc_eval CFSG.KC.BM.P7R S11 CFSG.KC.BM.Twin.prod 4370 0 0 R11 R11
#kc_eval CFSG.KC.BM.P7R T11 CFSG.KC.BM.Twin.prod 4370 0 0 S11 S11
#kc_eval CFSG.KC.BM.P7R Prk11 CFSG.KC.BM.Twin.rank 4370 0 0 T11 1 1
#kc_eval CFSG.KC.BM.P7R Rrk11 CFSG.KC.BM.Twin.polyMul 4370 0 0 Prk11 T11 1 1
