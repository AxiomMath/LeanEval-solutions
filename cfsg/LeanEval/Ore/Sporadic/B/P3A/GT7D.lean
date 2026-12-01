module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import LeanEval.Ore.Sporadic.B.P3A.TreeBaseD

#kc_eval CFSG.KC.BM.P3A TU7_2 CFSG.KC.BM.Twin.prod 4370 0 0 DI GC
#kc_eval CFSG.KC.BM.P3A TU7_3 CFSG.KC.BM.Twin.prod 4370 0 0 TU7_2 GC
#kc_eval CFSG.KC.BM.P3A TU7_4 CFSG.KC.BM.Twin.prod 4370 0 0 TU7_3 DI
#kc_eval CFSG.KC.BM.P3A TU7_5 CFSG.KC.BM.Twin.prod 4370 0 0 TU7_4 GC
#kc_eval CFSG.KC.BM.P3A TU7_6 CFSG.KC.BM.Twin.prod 4370 0 0 TU7_5 GC
#kc_eval CFSG.KC.BM.P3A TU7_7 CFSG.KC.BM.Twin.prod 4370 0 0 TU7_6 GC
#kc_eval CFSG.KC.BM.P3A TU7_8 CFSG.KC.BM.Twin.prod 4370 0 0 TU7_7 DI
#kc_eval CFSG.KC.BM.P3A TU7_9 CFSG.KC.BM.Twin.prod 4370 0 0 TU7_8 DI
#kc_eval CFSG.KC.BM.P3A TU7_10 CFSG.KC.BM.Twin.prod 4370 0 0 TU7_9 DI
#kc_eval CFSG.KC.BM.P3A TU7_11 CFSG.KC.BM.Twin.prod 4370 0 0 TU7_10 GD
#kc_eval CFSG.KC.BM.P3A TU7_12 CFSG.KC.BM.Twin.prod 4370 0 0 TU7_11 DI
#kc_eval CFSG.KC.BM.P3A TV7_2 CFSG.KC.BM.Twin.prod 4370 0 0 GD GD
#kc_eval CFSG.KC.BM.P3A TV7_3 CFSG.KC.BM.Twin.prod 4370 0 0 TV7_2 GC
#kc_eval CFSG.KC.BM.P3A TV7_4 CFSG.KC.BM.Twin.prod 4370 0 0 TV7_3 GD
#kc_eval CFSG.KC.BM.P3A TV7_5 CFSG.KC.BM.Twin.prod 4370 0 0 TV7_4 GD
#kc_eval CFSG.KC.BM.P3A TV7_6 CFSG.KC.BM.Twin.prod 4370 0 0 TV7_5 GC
#kc_eval CFSG.KC.BM.P3A TV7_7 CFSG.KC.BM.Twin.prod 4370 0 0 TV7_6 GD
#kc_eval CFSG.KC.BM.P3A PU7_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TU7_12 TU7_12
#kc_eval CFSG.KC.BM.P3A PU7_q2 CFSG.KC.BM.Twin.prod 4370 0 0 PU7_q1 PU7_q1
#kc_eval CFSG.KC.BM.P3A PU7_q3 CFSG.KC.BM.Twin.prod 4370 0 0 PU7_q2 PU7_q2
#kc_eval CFSG.KC.BM.P3A PU7_a0 CFSG.KC.BM.Twin.prod 4370 0 0 PU7_q2 PU7_q3
#kc_eval CFSG.KC.BM.P3A PV7_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TV7_7 TV7_7
#kc_eval CFSG.KC.BM.P3A PV7_q2 CFSG.KC.BM.Twin.prod 4370 0 0 PV7_q1 PV7_q1
#kc_eval CFSG.KC.BM.P3A PV7_q3 CFSG.KC.BM.Twin.prod 4370 0 0 PV7_q2 PV7_q2
#kc_eval CFSG.KC.BM.P3A PV7_a0 CFSG.KC.BM.Twin.prod 4370 0 0 TV7_7 PV7_q1
#kc_eval CFSG.KC.BM.P3A PV7_a1 CFSG.KC.BM.Twin.prod 4370 0 0 PV7_a0 PV7_q2
#kc_eval CFSG.KC.BM.P3A PV7_a2 CFSG.KC.BM.Twin.prod 4370 0 0 PV7_a1 PV7_q3
#kc_eval CFSG.KC.BM.P3A QG7 CFSG.KC.BM.Twin.prod 4370 0 0 PU7_a0 PV7_a2
#kc_eval CFSG.KC.BM.P3A QGA7 CFSG.KC.BM.Twin.prod 4370 0 0 QG7 CFSG.KC.BM.Seeds.A1
