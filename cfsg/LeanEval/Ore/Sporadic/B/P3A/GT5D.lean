module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import LeanEval.Ore.Sporadic.B.P3A.TreeBaseD

#kc_eval CFSG.KC.BM.P3A TU5_2 CFSG.KC.BM.Twin.prod 4370 0 0 GC DI
#kc_eval CFSG.KC.BM.P3A TU5_3 CFSG.KC.BM.Twin.prod 4370 0 0 TU5_2 DI
#kc_eval CFSG.KC.BM.P3A TU5_4 CFSG.KC.BM.Twin.prod 4370 0 0 TU5_3 DI
#kc_eval CFSG.KC.BM.P3A TU5_5 CFSG.KC.BM.Twin.prod 4370 0 0 TU5_4 DI
#kc_eval CFSG.KC.BM.P3A TU5_6 CFSG.KC.BM.Twin.prod 4370 0 0 TU5_5 GC
#kc_eval CFSG.KC.BM.P3A TU5_7 CFSG.KC.BM.Twin.prod 4370 0 0 TU5_6 DI
#kc_eval CFSG.KC.BM.P3A TU5_8 CFSG.KC.BM.Twin.prod 4370 0 0 TU5_7 DI
#kc_eval CFSG.KC.BM.P3A TU5_9 CFSG.KC.BM.Twin.prod 4370 0 0 TU5_8 DI
#kc_eval CFSG.KC.BM.P3A TV5_2 CFSG.KC.BM.Twin.prod 4370 0 0 GD GD
#kc_eval CFSG.KC.BM.P3A TV5_3 CFSG.KC.BM.Twin.prod 4370 0 0 TV5_2 GD
#kc_eval CFSG.KC.BM.P3A TV5_4 CFSG.KC.BM.Twin.prod 4370 0 0 TV5_3 GC
#kc_eval CFSG.KC.BM.P3A TV5_5 CFSG.KC.BM.Twin.prod 4370 0 0 TV5_4 DI
#kc_eval CFSG.KC.BM.P3A TV5_6 CFSG.KC.BM.Twin.prod 4370 0 0 TV5_5 GC
#kc_eval CFSG.KC.BM.P3A TV5_7 CFSG.KC.BM.Twin.prod 4370 0 0 TV5_6 DI
#kc_eval CFSG.KC.BM.P3A TV5_8 CFSG.KC.BM.Twin.prod 4370 0 0 TV5_7 GC
#kc_eval CFSG.KC.BM.P3A TV5_9 CFSG.KC.BM.Twin.prod 4370 0 0 TV5_8 GD
#kc_eval CFSG.KC.BM.P3A TV5_10 CFSG.KC.BM.Twin.prod 4370 0 0 TV5_9 GD
#kc_eval CFSG.KC.BM.P3A TV5_11 CFSG.KC.BM.Twin.prod 4370 0 0 TV5_10 GD
#kc_eval CFSG.KC.BM.P3A TV5_12 CFSG.KC.BM.Twin.prod 4370 0 0 TV5_11 GD
#kc_eval CFSG.KC.BM.P3A PU5_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TU5_9 TU5_9
#kc_eval CFSG.KC.BM.P3A PU5_q2 CFSG.KC.BM.Twin.prod 4370 0 0 PU5_q1 PU5_q1
#kc_eval CFSG.KC.BM.P3A PV5_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TV5_12 TV5_12
#kc_eval CFSG.KC.BM.P3A PV5_a0 CFSG.KC.BM.Twin.prod 4370 0 0 TV5_12 PV5_q1
#kc_eval CFSG.KC.BM.P3A QG5 CFSG.KC.BM.Twin.prod 4370 0 0 PU5_q2 PV5_a0
#kc_eval CFSG.KC.BM.P3A QGA5 CFSG.KC.BM.Twin.prod 4370 0 0 QG5 CFSG.KC.BM.Seeds.A1
