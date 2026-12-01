module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import LeanEval.Ore.Sporadic.B.P3A.TreeBaseD

#kc_eval CFSG.KC.BM.P3A TU6_2 CFSG.KC.BM.Twin.prod 4370 0 0 GD GC
#kc_eval CFSG.KC.BM.P3A TU6_3 CFSG.KC.BM.Twin.prod 4370 0 0 TU6_2 GD
#kc_eval CFSG.KC.BM.P3A TU6_4 CFSG.KC.BM.Twin.prod 4370 0 0 TU6_3 GD
#kc_eval CFSG.KC.BM.P3A TU6_5 CFSG.KC.BM.Twin.prod 4370 0 0 TU6_4 GD
#kc_eval CFSG.KC.BM.P3A TU6_6 CFSG.KC.BM.Twin.prod 4370 0 0 TU6_5 DI
#kc_eval CFSG.KC.BM.P3A TU6_7 CFSG.KC.BM.Twin.prod 4370 0 0 TU6_6 GC
#kc_eval CFSG.KC.BM.P3A TU6_8 CFSG.KC.BM.Twin.prod 4370 0 0 TU6_7 DI
#kc_eval CFSG.KC.BM.P3A TU6_9 CFSG.KC.BM.Twin.prod 4370 0 0 TU6_8 DI
#kc_eval CFSG.KC.BM.P3A TU6_10 CFSG.KC.BM.Twin.prod 4370 0 0 TU6_9 GC
#kc_eval CFSG.KC.BM.P3A TU6_11 CFSG.KC.BM.Twin.prod 4370 0 0 TU6_10 GD
#kc_eval CFSG.KC.BM.P3A TV6_2 CFSG.KC.BM.Twin.prod 4370 0 0 GC GD
#kc_eval CFSG.KC.BM.P3A TV6_3 CFSG.KC.BM.Twin.prod 4370 0 0 TV6_2 GD
#kc_eval CFSG.KC.BM.P3A TV6_4 CFSG.KC.BM.Twin.prod 4370 0 0 TV6_3 GD
#kc_eval CFSG.KC.BM.P3A TV6_5 CFSG.KC.BM.Twin.prod 4370 0 0 TV6_4 GC
#kc_eval CFSG.KC.BM.P3A TV6_6 CFSG.KC.BM.Twin.prod 4370 0 0 TV6_5 GC
#kc_eval CFSG.KC.BM.P3A TV6_7 CFSG.KC.BM.Twin.prod 4370 0 0 TV6_6 GC
#kc_eval CFSG.KC.BM.P3A TV6_8 CFSG.KC.BM.Twin.prod 4370 0 0 TV6_7 GD
#kc_eval CFSG.KC.BM.P3A TV6_9 CFSG.KC.BM.Twin.prod 4370 0 0 TV6_8 GD
#kc_eval CFSG.KC.BM.P3A TV6_10 CFSG.KC.BM.Twin.prod 4370 0 0 TV6_9 GD
#kc_eval CFSG.KC.BM.P3A TV6_11 CFSG.KC.BM.Twin.prod 4370 0 0 TV6_10 GC
#kc_eval CFSG.KC.BM.P3A TV6_12 CFSG.KC.BM.Twin.prod 4370 0 0 TV6_11 GD
#kc_eval CFSG.KC.BM.P3A TV6_13 CFSG.KC.BM.Twin.prod 4370 0 0 TV6_12 GD
#kc_eval CFSG.KC.BM.P3A TV6_14 CFSG.KC.BM.Twin.prod 4370 0 0 TV6_13 GD
#kc_eval CFSG.KC.BM.P3A PU6_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TU6_11 TU6_11
#kc_eval CFSG.KC.BM.P3A PU6_q2 CFSG.KC.BM.Twin.prod 4370 0 0 PU6_q1 PU6_q1
#kc_eval CFSG.KC.BM.P3A PV6_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TV6_14 TV6_14
#kc_eval CFSG.KC.BM.P3A PV6_q2 CFSG.KC.BM.Twin.prod 4370 0 0 PV6_q1 PV6_q1
#kc_eval CFSG.KC.BM.P3A PV6_a0 CFSG.KC.BM.Twin.prod 4370 0 0 TV6_14 PV6_q2
#kc_eval CFSG.KC.BM.P3A QG6 CFSG.KC.BM.Twin.prod 4370 0 0 PU6_q2 PV6_a0
#kc_eval CFSG.KC.BM.P3A QGA6 CFSG.KC.BM.Twin.prod 4370 0 0 QG6 CFSG.KC.BM.Seeds.A1
