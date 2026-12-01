module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import LeanEval.Ore.Sporadic.B.P3A.TreeBaseD

#kc_eval CFSG.KC.BM.P3A TU0_2 CFSG.KC.BM.Twin.prod 4370 0 0 DI GC
#kc_eval CFSG.KC.BM.P3A TU0_3 CFSG.KC.BM.Twin.prod 4370 0 0 TU0_2 DI
#kc_eval CFSG.KC.BM.P3A TU0_4 CFSG.KC.BM.Twin.prod 4370 0 0 TU0_3 DI
#kc_eval CFSG.KC.BM.P3A TU0_5 CFSG.KC.BM.Twin.prod 4370 0 0 TU0_4 DI
#kc_eval CFSG.KC.BM.P3A TU0_6 CFSG.KC.BM.Twin.prod 4370 0 0 TU0_5 GC
#kc_eval CFSG.KC.BM.P3A TU0_7 CFSG.KC.BM.Twin.prod 4370 0 0 TU0_6 GD
#kc_eval CFSG.KC.BM.P3A TU0_8 CFSG.KC.BM.Twin.prod 4370 0 0 TU0_7 GD
#kc_eval CFSG.KC.BM.P3A TV0_2 CFSG.KC.BM.Twin.prod 4370 0 0 GC GD
#kc_eval CFSG.KC.BM.P3A TV0_3 CFSG.KC.BM.Twin.prod 4370 0 0 TV0_2 GD
#kc_eval CFSG.KC.BM.P3A TV0_4 CFSG.KC.BM.Twin.prod 4370 0 0 TV0_3 GC
#kc_eval CFSG.KC.BM.P3A TV0_5 CFSG.KC.BM.Twin.prod 4370 0 0 TV0_4 GD
#kc_eval CFSG.KC.BM.P3A TV0_6 CFSG.KC.BM.Twin.prod 4370 0 0 TV0_5 GD
#kc_eval CFSG.KC.BM.P3A TV0_7 CFSG.KC.BM.Twin.prod 4370 0 0 TV0_6 GD
#kc_eval CFSG.KC.BM.P3A PU0_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TU0_8 TU0_8
#kc_eval CFSG.KC.BM.P3A PU0_q2 CFSG.KC.BM.Twin.prod 4370 0 0 PU0_q1 PU0_q1
#kc_eval CFSG.KC.BM.P3A PV0_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TV0_7 TV0_7
#kc_eval CFSG.KC.BM.P3A PV0_q2 CFSG.KC.BM.Twin.prod 4370 0 0 PV0_q1 PV0_q1
#kc_eval CFSG.KC.BM.P3A PV0_q3 CFSG.KC.BM.Twin.prod 4370 0 0 PV0_q2 PV0_q2
#kc_eval CFSG.KC.BM.P3A PV0_a0 CFSG.KC.BM.Twin.prod 4370 0 0 TV0_7 PV0_q1
#kc_eval CFSG.KC.BM.P3A PV0_a1 CFSG.KC.BM.Twin.prod 4370 0 0 PV0_a0 PV0_q2
#kc_eval CFSG.KC.BM.P3A PV0_a2 CFSG.KC.BM.Twin.prod 4370 0 0 PV0_a1 PV0_q3
#kc_eval CFSG.KC.BM.P3A QG0 CFSG.KC.BM.Twin.prod 4370 0 0 PU0_q2 PV0_a2
#kc_eval CFSG.KC.BM.P3A QGA0 CFSG.KC.BM.Twin.prod 4370 0 0 QG0 CFSG.KC.BM.Seeds.A1
