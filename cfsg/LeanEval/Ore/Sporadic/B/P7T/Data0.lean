module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
import CFSG.Certificates.Kernel.BabyMonster.Seeds.Data0
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data0
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data1
import CFSG.Certificates.Kernel.BabyMonster.SevenLocal.Data2
import CFSG.Certificates.Kernel.BabyMonster.Seven.Data3
import LeanEval.Ore.Sporadic.B.P7K.RkID

#kc_eval CFSG.KC.BM.P7T v1 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.Seeds.A1 CFSG.KC.BM.Seeds.A2
#kc_eval CFSG.KC.BM.P7T v2 CFSG.KC.BM.Twin.inv 4370 0 0 CFSG.KC.BM.SevenLocal.s3
#kc_eval CFSG.KC.BM.P7T v3 CFSG.KC.BM.Twin.inv 4370 0 0 CFSG.KC.BM.SevenLocal.s4
#kc_eval CFSG.KC.BM.P7T v4 CFSG.KC.BM.Twin.inv 4370 0 0 CFSG.KC.BM.SevenLocal.f
#kc_eval CFSG.KC.BM.P7T v5 CFSG.KC.BM.Twin.inv 4370 0 0 CFSG.KC.BM.SevenLocal.u2
#kc_eval CFSG.KC.BM.P7T v13 CFSG.KC.BM.Twin.inv 4370 0 0 CFSG.KC.BM.Seeds.A1
#kc_eval CFSG.KC.BM.P7T v14 CFSG.KC.BM.Twin.inv 4370 0 0 CFSG.KC.BM.Seeds.A2
#kc_eval CFSG.KC.BM.P7T v15 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.Seeds.A2 CFSG.KC.BM.Seeds.A1
#kc_eval CFSG.KC.BM.P7T v6 CFSG.KC.BM.Twin.prod 4370 0 0 v4 v5
#kc_eval CFSG.KC.BM.P7T v16 CFSG.KC.BM.Twin.prod 4370 0 0 v13 v14
#kc_eval CFSG.KC.BM.P7T v18 CFSG.KC.BM.Twin.prod 4370 0 0 v15 v13
#kc_eval CFSG.KC.BM.P7T v19 CFSG.KC.BM.Twin.prod 4370 0 0 v14 v13
#kc_eval CFSG.KC.BM.P7T v20 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.Seeds.A2 v1
#kc_eval CFSG.KC.BM.P7T v32 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.Seeds.A2 v13
#kc_eval CFSG.KC.BM.P7T v33 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.Seeds.A1 v14
#kc_eval CFSG.KC.BM.P7T v181 CFSG.KC.BM.Twin.prod 4370 0 0 v2 v4
