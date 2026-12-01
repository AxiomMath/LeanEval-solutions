module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import LeanEval.Ore.Sporadic.B.P3A.TreeBaseD

#kc_eval CFSG.KC.BM.P3A TU9_2 CFSG.KC.BM.Twin.prod 4370 0 0 GC DI
#kc_eval CFSG.KC.BM.P3A TU9_3 CFSG.KC.BM.Twin.prod 4370 0 0 TU9_2 DI
#kc_eval CFSG.KC.BM.P3A TU9_4 CFSG.KC.BM.Twin.prod 4370 0 0 TU9_3 GC
#kc_eval CFSG.KC.BM.P3A TU9_5 CFSG.KC.BM.Twin.prod 4370 0 0 TU9_4 DI
#kc_eval CFSG.KC.BM.P3A TU9_6 CFSG.KC.BM.Twin.prod 4370 0 0 TU9_5 GC
#kc_eval CFSG.KC.BM.P3A TU9_7 CFSG.KC.BM.Twin.prod 4370 0 0 TU9_6 DI
#kc_eval CFSG.KC.BM.P3A TV9_6 CFSG.KC.BM.Twin.prod 4370 0 0 TU9_5 DI
#kc_eval CFSG.KC.BM.P3A TV9_7 CFSG.KC.BM.Twin.prod 4370 0 0 TV9_6 GC
#kc_eval CFSG.KC.BM.P3A TV9_8 CFSG.KC.BM.Twin.prod 4370 0 0 TV9_7 DI
#kc_eval CFSG.KC.BM.P3A TV9_9 CFSG.KC.BM.Twin.prod 4370 0 0 TV9_8 GC
#kc_eval CFSG.KC.BM.P3A TV9_10 CFSG.KC.BM.Twin.prod 4370 0 0 TV9_9 DI
#kc_eval CFSG.KC.BM.P3A TV9_11 CFSG.KC.BM.Twin.prod 4370 0 0 TV9_10 DI
#kc_eval CFSG.KC.BM.P3A PU9_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TU9_7 TU9_7
#kc_eval CFSG.KC.BM.P3A PU9_q2 CFSG.KC.BM.Twin.prod 4370 0 0 PU9_q1 PU9_q1
#kc_eval CFSG.KC.BM.P3A PU9_a0 CFSG.KC.BM.Twin.prod 4370 0 0 PU9_q1 PU9_q2
#kc_eval CFSG.KC.BM.P3A PV9_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TV9_11 TV9_11
#kc_eval CFSG.KC.BM.P3A PV9_q2 CFSG.KC.BM.Twin.prod 4370 0 0 PV9_q1 PV9_q1
#kc_eval CFSG.KC.BM.P3A PV9_q3 CFSG.KC.BM.Twin.prod 4370 0 0 PV9_q2 PV9_q2
#kc_eval CFSG.KC.BM.P3A PV9_a0 CFSG.KC.BM.Twin.prod 4370 0 0 TV9_11 PV9_q1
#kc_eval CFSG.KC.BM.P3A PV9_a1 CFSG.KC.BM.Twin.prod 4370 0 0 PV9_a0 PV9_q2
#kc_eval CFSG.KC.BM.P3A PV9_a2 CFSG.KC.BM.Twin.prod 4370 0 0 PV9_a1 PV9_q3
#kc_eval CFSG.KC.BM.P3A QG9 CFSG.KC.BM.Twin.prod 4370 0 0 PU9_a0 PV9_a2
#kc_eval CFSG.KC.BM.P3A QGA9 CFSG.KC.BM.Twin.prod 4370 0 0 QG9 CFSG.KC.BM.Seeds.A1
