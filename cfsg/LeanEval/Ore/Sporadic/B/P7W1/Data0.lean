module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
import CFSG.Certificates.Kernel.BabyMonster.Seeds.Data0
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data0
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data1
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data2
import CFSG.Certificates.Kernel.BabyMonster.Seven.Data3
import LeanEval.Ore.Sporadic.B.P7K.RkID
public import LeanEval.Ore.Sporadic.B.P7T.Data0
public import LeanEval.Ore.Sporadic.B.P7T.Data57

#kc_eval CFSG.KC.BM.P7W1 v1 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.P7R.u2i CFSG.KC.BM.SevenLocal.s4
#kc_eval CFSG.KC.BM.P7W1 v3 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.SevenLocal.u2 CFSG.KC.BM.SevenLocal.f
#kc_eval CFSG.KC.BM.P7W1 v10 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.P7T.v16 CFSG.KC.BM.Seeds.A1
#kc_eval CFSG.KC.BM.P7W1 v21 CFSG.KC.BM.Twin.inv 4370 0 0 CFSG.KC.BM.Seven.x
#kc_eval CFSG.KC.BM.P7W1 v2 CFSG.KC.BM.Twin.prod 4370 0 0 v1 CFSG.KC.BM.SevenLocal.u2
#kc_eval CFSG.KC.BM.P7W1 v4 CFSG.KC.BM.Twin.prod 4370 0 0 v3 CFSG.KC.BM.P7R.u2i
#kc_eval CFSG.KC.BM.P7W1 v11 CFSG.KC.BM.Twin.inv 4370 0 0 v10
#kc_eval CFSG.KC.BM.P7W1 v5 CFSG.KC.BM.Twin.prod 4370 0 0 v4 CFSG.KC.BM.SevenLocal.f
#kc_eval CFSG.KC.BM.P7W1 v6 CFSG.KC.BM.Twin.prod 4370 0 0 v5 CFSG.KC.BM.SevenLocal.s3
#kc_eval CFSG.KC.BM.P7W1 v7 CFSG.KC.BM.Twin.prod 4370 0 0 v6 CFSG.KC.BM.SevenLocal.f
#kc_eval CFSG.KC.BM.P7W1 v8 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.P7T.v922 v7
#kc_eval CFSG.KC.BM.P7W1 v9 CFSG.KC.BM.Twin.prod 4370 0 0 v8 v2
#kc_eval CFSG.KC.BM.P7W1 v24 CFSG.KC.BM.Twin.prod 4370 0 0 v21 v8
#kc_eval CFSG.KC.BM.P7W1 v12 CFSG.KC.BM.Twin.prod 4370 0 0 v10 v9
#kc_eval CFSG.KC.BM.P7W1 v13 CFSG.KC.BM.Twin.prod 4370 0 0 v12 v11
#kc_eval CFSG.KC.BM.P7W1 v14 CFSG.KC.BM.Twin.prod 4370 0 0 v8 v13
