module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import LeanEval.Ore.Sporadic.B.P3A.TreeBaseD

#kc_eval CFSG.KC.BM.P3A TU3_2 CFSG.KC.BM.Twin.prod 4370 0 0 DI GD
#kc_eval CFSG.KC.BM.P3A TU3_3 CFSG.KC.BM.Twin.prod 4370 0 0 TU3_2 GC
#kc_eval CFSG.KC.BM.P3A TU3_4 CFSG.KC.BM.Twin.prod 4370 0 0 TU3_3 GD
#kc_eval CFSG.KC.BM.P3A TU3_5 CFSG.KC.BM.Twin.prod 4370 0 0 TU3_4 DI
#kc_eval CFSG.KC.BM.P3A TU3_6 CFSG.KC.BM.Twin.prod 4370 0 0 TU3_5 DI
#kc_eval CFSG.KC.BM.P3A TU3_7 CFSG.KC.BM.Twin.prod 4370 0 0 TU3_6 GC
#kc_eval CFSG.KC.BM.P3A TU3_8 CFSG.KC.BM.Twin.prod 4370 0 0 TU3_7 DI
#kc_eval CFSG.KC.BM.P3A TU3_9 CFSG.KC.BM.Twin.prod 4370 0 0 TU3_8 GC
#kc_eval CFSG.KC.BM.P3A TU3_10 CFSG.KC.BM.Twin.prod 4370 0 0 TU3_9 GD
#kc_eval CFSG.KC.BM.P3A TU3_11 CFSG.KC.BM.Twin.prod 4370 0 0 TU3_10 GC
#kc_eval CFSG.KC.BM.P3A TU3_12 CFSG.KC.BM.Twin.prod 4370 0 0 TU3_11 GD
#kc_eval CFSG.KC.BM.P3A TV3_2 CFSG.KC.BM.Twin.prod 4370 0 0 GC GD
#kc_eval CFSG.KC.BM.P3A TV3_3 CFSG.KC.BM.Twin.prod 4370 0 0 TV3_2 GD
#kc_eval CFSG.KC.BM.P3A TV3_4 CFSG.KC.BM.Twin.prod 4370 0 0 TV3_3 GD
#kc_eval CFSG.KC.BM.P3A TV3_5 CFSG.KC.BM.Twin.prod 4370 0 0 TV3_4 GC
#kc_eval CFSG.KC.BM.P3A TV3_6 CFSG.KC.BM.Twin.prod 4370 0 0 TV3_5 GC
#kc_eval CFSG.KC.BM.P3A TV3_7 CFSG.KC.BM.Twin.prod 4370 0 0 TV3_6 GC
#kc_eval CFSG.KC.BM.P3A TV3_8 CFSG.KC.BM.Twin.prod 4370 0 0 TV3_7 GD
#kc_eval CFSG.KC.BM.P3A TV3_9 CFSG.KC.BM.Twin.prod 4370 0 0 TV3_8 GD
#kc_eval CFSG.KC.BM.P3A TV3_10 CFSG.KC.BM.Twin.prod 4370 0 0 TV3_9 GD
#kc_eval CFSG.KC.BM.P3A TV3_11 CFSG.KC.BM.Twin.prod 4370 0 0 TV3_10 GC
#kc_eval CFSG.KC.BM.P3A TV3_12 CFSG.KC.BM.Twin.prod 4370 0 0 TV3_11 GD
#kc_eval CFSG.KC.BM.P3A TV3_13 CFSG.KC.BM.Twin.prod 4370 0 0 TV3_12 GD
#kc_eval CFSG.KC.BM.P3A TV3_14 CFSG.KC.BM.Twin.prod 4370 0 0 TV3_13 GD
#kc_eval CFSG.KC.BM.P3A PV3_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TV3_14 TV3_14
#kc_eval CFSG.KC.BM.P3A PV3_q2 CFSG.KC.BM.Twin.prod 4370 0 0 PV3_q1 PV3_q1
#kc_eval CFSG.KC.BM.P3A PV3_a0 CFSG.KC.BM.Twin.prod 4370 0 0 TV3_14 PV3_q2
#kc_eval CFSG.KC.BM.P3A QG3 CFSG.KC.BM.Twin.prod 4370 0 0 TU3_12 PV3_a0
#kc_eval CFSG.KC.BM.P3A QGA3 CFSG.KC.BM.Twin.prod 4370 0 0 QG3 CFSG.KC.BM.Seeds.A1
