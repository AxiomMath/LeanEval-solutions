module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
meta import CFSG.Certificates.Kernel.BabyMonster.TwinRank
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data0
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data1
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data2
import LeanEval.Ore.Sporadic.B.P7K.RkID

#kc_eval CFSG.KC.BM.P7R R5 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.SevenLocal.u2 fi u2i fi u1i CFSG.KC.BM.SevenLocal.u2
#kc_eval CFSG.KC.BM.P7R S5 CFSG.KC.BM.Twin.prod 4370 0 0 R5 R5
#kc_eval CFSG.KC.BM.P7R Prk5 CFSG.KC.BM.Twin.rank 4370 0 0 S5 1 1
#kc_eval CFSG.KC.BM.P7R Rrk5 CFSG.KC.BM.Twin.polyMul 4370 0 0 Prk5 S5 1 1
