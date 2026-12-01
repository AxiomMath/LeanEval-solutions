module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import LeanEval.Ore.Sporadic.B.P3A.TreeBaseD

#kc_eval CFSG.KC.BM.P3A TU4_2 CFSG.KC.BM.Twin.prod 4370 0 0 GD GD
#kc_eval CFSG.KC.BM.P3A TU4_3 CFSG.KC.BM.Twin.prod 4370 0 0 TU4_2 GD
#kc_eval CFSG.KC.BM.P3A TU4_4 CFSG.KC.BM.Twin.prod 4370 0 0 TU4_3 GD
#kc_eval CFSG.KC.BM.P3A TU4_5 CFSG.KC.BM.Twin.prod 4370 0 0 TU4_4 GC
#kc_eval CFSG.KC.BM.P3A TU4_6 CFSG.KC.BM.Twin.prod 4370 0 0 TU4_5 GD
#kc_eval CFSG.KC.BM.P3A TU4_7 CFSG.KC.BM.Twin.prod 4370 0 0 TU4_6 GC
#kc_eval CFSG.KC.BM.P3A TV4_2 CFSG.KC.BM.Twin.prod 4370 0 0 GD GC
#kc_eval CFSG.KC.BM.P3A TV4_3 CFSG.KC.BM.Twin.prod 4370 0 0 TV4_2 DI
#kc_eval CFSG.KC.BM.P3A TV4_4 CFSG.KC.BM.Twin.prod 4370 0 0 TV4_3 GC
#kc_eval CFSG.KC.BM.P3A TV4_5 CFSG.KC.BM.Twin.prod 4370 0 0 TV4_4 GD
#kc_eval CFSG.KC.BM.P3A TV4_6 CFSG.KC.BM.Twin.prod 4370 0 0 TV4_5 GC
#kc_eval CFSG.KC.BM.P3A TV4_7 CFSG.KC.BM.Twin.prod 4370 0 0 TV4_6 GD
#kc_eval CFSG.KC.BM.P3A TV4_8 CFSG.KC.BM.Twin.prod 4370 0 0 TV4_7 GD
#kc_eval CFSG.KC.BM.P3A TV4_9 CFSG.KC.BM.Twin.prod 4370 0 0 TV4_8 GC
#kc_eval CFSG.KC.BM.P3A TV4_10 CFSG.KC.BM.Twin.prod 4370 0 0 TV4_9 DI
#kc_eval CFSG.KC.BM.P3A TV4_11 CFSG.KC.BM.Twin.prod 4370 0 0 TV4_10 GD
#kc_eval CFSG.KC.BM.P3A TV4_12 CFSG.KC.BM.Twin.prod 4370 0 0 TV4_11 GD
#kc_eval CFSG.KC.BM.P3A TV4_13 CFSG.KC.BM.Twin.prod 4370 0 0 TV4_12 GC
#kc_eval CFSG.KC.BM.P3A TV4_14 CFSG.KC.BM.Twin.prod 4370 0 0 TV4_13 GD
#kc_eval CFSG.KC.BM.P3A PU4_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TU4_7 TU4_7
#kc_eval CFSG.KC.BM.P3A PU4_q2 CFSG.KC.BM.Twin.prod 4370 0 0 PU4_q1 PU4_q1
#kc_eval CFSG.KC.BM.P3A PU4_a0 CFSG.KC.BM.Twin.prod 4370 0 0 PU4_q1 PU4_q2
#kc_eval CFSG.KC.BM.P3A PV4_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TV4_14 TV4_14
#kc_eval CFSG.KC.BM.P3A PV4_q2 CFSG.KC.BM.Twin.prod 4370 0 0 PV4_q1 PV4_q1
#kc_eval CFSG.KC.BM.P3A PV4_a0 CFSG.KC.BM.Twin.prod 4370 0 0 TV4_14 PV4_q1
#kc_eval CFSG.KC.BM.P3A PV4_a1 CFSG.KC.BM.Twin.prod 4370 0 0 PV4_a0 PV4_q2
#kc_eval CFSG.KC.BM.P3A QG4 CFSG.KC.BM.Twin.prod 4370 0 0 PU4_a0 PV4_a1
#kc_eval CFSG.KC.BM.P3A QGA4 CFSG.KC.BM.Twin.prod 4370 0 0 QG4 CFSG.KC.BM.Seeds.A1
