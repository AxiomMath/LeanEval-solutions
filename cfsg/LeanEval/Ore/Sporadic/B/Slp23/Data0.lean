module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Data0

#kc_eval CFSG.KC.BM.S23 v1 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.Seeds.A1 CFSG.KC.BM.Seeds.A2
#kc_eval CFSG.KC.BM.S23 v2 CFSG.KC.BM.Twin.prod 4370 0 0 v1 CFSG.KC.BM.Seeds.A2
#kc_eval CFSG.KC.BM.S23 v3 CFSG.KC.BM.Twin.prod 4370 0 0 v1 v1
#kc_eval CFSG.KC.BM.S23 v4 CFSG.KC.BM.Twin.prod 4370 0 0 v3 v3
#kc_eval CFSG.KC.BM.S23 v5 CFSG.KC.BM.Twin.prod 4370 0 0 v4 v2
#kc_eval CFSG.KC.BM.S23 v6 CFSG.KC.BM.Twin.prod 4370 0 0 v5 v5
#kc_eval CFSG.KC.BM.S23 v7 CFSG.KC.BM.Twin.prod 4370 0 0 v5 v6
#kc_eval CFSG.KC.BM.S23 v8 CFSG.KC.BM.Twin.prod 4370 0 0 v7 v7
#kc_eval CFSG.KC.BM.S23 v9 CFSG.KC.BM.Twin.prod 4370 0 0 v8 v8
#kc_eval CFSG.KC.BM.S23 Z CFSG.KC.BM.Twin.prod 4370 0 0 v9 v9
#kc_eval CFSG.KC.BM.S23 v11 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.Seeds.A1 Z
#kc_eval CFSG.KC.BM.S23 v12 CFSG.KC.BM.Twin.prod 4370 0 0 v11 v11
#kc_eval CFSG.KC.BM.S23 v13 CFSG.KC.BM.Twin.inv 4370 0 0 v12
#kc_eval CFSG.KC.BM.S23 v14 CFSG.KC.BM.Twin.inv 4370 0 0 v5
#kc_eval CFSG.KC.BM.S23 v15 CFSG.KC.BM.Twin.prod 4370 0 0 v5 v12
#kc_eval CFSG.KC.BM.S23 v16 CFSG.KC.BM.Twin.prod 4370 0 0 v15 v5
#kc_eval CFSG.KC.BM.S23 v17 CFSG.KC.BM.Twin.prod 4370 0 0 v16 v5
#kc_eval CFSG.KC.BM.S23 v18 CFSG.KC.BM.Twin.prod 4370 0 0 v17 v12
#kc_eval CFSG.KC.BM.S23 v19 CFSG.KC.BM.Twin.prod 4370 0 0 v18 v5
#kc_eval CFSG.KC.BM.S23 v20 CFSG.KC.BM.Twin.prod 4370 0 0 v19 v12
