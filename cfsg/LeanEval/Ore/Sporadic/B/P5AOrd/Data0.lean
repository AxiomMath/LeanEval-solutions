module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Data0

#kc_eval CFSG.KC.BM.P5AOrd v1 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.Seeds.A1 CFSG.KC.BM.Seeds.A2
#kc_eval CFSG.KC.BM.P5AOrd v2 CFSG.KC.BM.Twin.prod 4370 0 0 v1 CFSG.KC.BM.Seeds.A2
#kc_eval CFSG.KC.BM.P5AOrd v3 CFSG.KC.BM.Twin.prod 4370 0 0 v1 v2
#kc_eval CFSG.KC.BM.P5AOrd v4 CFSG.KC.BM.Twin.prod 4370 0 0 v1 v3
#kc_eval CFSG.KC.BM.P5AOrd v5 CFSG.KC.BM.Twin.prod 4370 0 0 v4 v1
#kc_eval CFSG.KC.BM.P5AOrd v6 CFSG.KC.BM.Twin.prod 4370 0 0 v5 v2
#kc_eval CFSG.KC.BM.P5AOrd v7 CFSG.KC.BM.Twin.prod 4370 0 0 v1 v6
#kc_eval CFSG.KC.BM.P5AOrd v8 CFSG.KC.BM.Twin.prod 4370 0 0 v1 v7
#kc_eval CFSG.KC.BM.P5AOrd G2 CFSG.KC.BM.Twin.prod 4370 0 0 v8 v6
#kc_eval CFSG.KC.BM.P5AOrd v10 CFSG.KC.BM.Twin.prod 4370 0 0 G2 G2
#kc_eval CFSG.KC.BM.P5AOrd v11 CFSG.KC.BM.Twin.prod 4370 0 0 v10 v10
#kc_eval CFSG.KC.BM.P5AOrd v12 CFSG.KC.BM.Twin.prod 4370 0 0 v11 v11
#kc_eval CFSG.KC.BM.P5AOrd v13 CFSG.KC.BM.Twin.prod 4370 0 0 v10 v11
#kc_eval CFSG.KC.BM.P5AOrd v14 CFSG.KC.BM.Twin.prod 4370 0 0 v13 v12
#kc_eval CFSG.KC.BM.P5AOrd v15 CFSG.KC.BM.Twin.prod 4370 0 0 v4 v5
#kc_eval CFSG.KC.BM.P5AOrd v16 CFSG.KC.BM.Twin.prod 4370 0 0 v15 v15
#kc_eval CFSG.KC.BM.P5AOrd v17 CFSG.KC.BM.Twin.prod 4370 0 0 v16 v16
#kc_eval CFSG.KC.BM.P5AOrd v18 CFSG.KC.BM.Twin.prod 4370 0 0 v17 v17
#kc_eval CFSG.KC.BM.P5AOrd v19 CFSG.KC.BM.Twin.prod 4370 0 0 v18 v18
#kc_eval CFSG.KC.BM.P5AOrd v20 CFSG.KC.BM.Twin.prod 4370 0 0 v15 v19
