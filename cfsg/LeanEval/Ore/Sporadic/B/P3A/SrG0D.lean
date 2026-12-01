module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import LeanEval.Ore.Sporadic.B.P3A.Data8

#kc_eval CFSG.KC.BM.P3AR CI CFSG.KC.BM.Twin.inv 4370 0 0 CFSG.KC.BM.P3A.v142
#kc_eval CFSG.KC.BM.P3AR DI CFSG.KC.BM.Twin.inv 4370 0 0 CFSG.KC.BM.P3A.v168
#kc_eval CFSG.KC.BM.P3AR BW_2 CFSG.KC.BM.Twin.prod 4370 0 0 DI CFSG.KC.BM.P3A.v142
#kc_eval CFSG.KC.BM.P3AR BW_3 CFSG.KC.BM.Twin.prod 4370 0 0 BW_2 CFSG.KC.BM.P3A.v168
#kc_eval CFSG.KC.BM.P3AR BW_4 CFSG.KC.BM.Twin.prod 4370 0 0 BW_3 CFSG.KC.BM.P3A.v168
#kc_eval CFSG.KC.BM.P3AR BW_5 CFSG.KC.BM.Twin.prod 4370 0 0 BW_4 CFSG.KC.BM.P3A.v168
#kc_eval CFSG.KC.BM.P3AR BW_6 CFSG.KC.BM.Twin.prod 4370 0 0 BW_5 CFSG.KC.BM.P3A.v142
#kc_eval CFSG.KC.BM.P3AR BW_7 CFSG.KC.BM.Twin.prod 4370 0 0 BW_6 DI
#kc_eval CFSG.KC.BM.P3AR BW_8 CFSG.KC.BM.Twin.prod 4370 0 0 BW_7 DI
#kc_eval CFSG.KC.BM.P3AR BW_9 CFSG.KC.BM.Twin.prod 4370 0 0 BW_8 DI
#kc_eval CFSG.KC.BM.P3AR BW_10 CFSG.KC.BM.Twin.prod 4370 0 0 BW_9 DI
#kc_eval CFSG.KC.BM.P3AR BW_11 CFSG.KC.BM.Twin.prod 4370 0 0 BW_10 DI
#kc_eval CFSG.KC.BM.P3AR BW_12 CFSG.KC.BM.Twin.prod 4370 0 0 BW_11 CFSG.KC.BM.P3A.v142
#kc_eval CFSG.KC.BM.P3AR BW_13 CFSG.KC.BM.Twin.prod 4370 0 0 BW_12 DI
#kc_eval CFSG.KC.BM.P3AR BI CFSG.KC.BM.Twin.inv 4370 0 0 BW_13
