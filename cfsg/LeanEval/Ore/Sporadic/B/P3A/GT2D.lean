module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import LeanEval.Ore.Sporadic.B.P3A.TreeBaseD

#kc_eval CFSG.KC.BM.P3A TU2_2 CFSG.KC.BM.Twin.prod 4370 0 0 DI GC
#kc_eval CFSG.KC.BM.P3A TU2_3 CFSG.KC.BM.Twin.prod 4370 0 0 TU2_2 DI
#kc_eval CFSG.KC.BM.P3A TU2_4 CFSG.KC.BM.Twin.prod 4370 0 0 TU2_3 GC
#kc_eval CFSG.KC.BM.P3A TU2_5 CFSG.KC.BM.Twin.prod 4370 0 0 TU2_4 GD
#kc_eval CFSG.KC.BM.P3A TU2_6 CFSG.KC.BM.Twin.prod 4370 0 0 TU2_5 GD
#kc_eval CFSG.KC.BM.P3A TU2_7 CFSG.KC.BM.Twin.prod 4370 0 0 TU2_6 GC
#kc_eval CFSG.KC.BM.P3A TV2_2 CFSG.KC.BM.Twin.prod 4370 0 0 GD GD
#kc_eval CFSG.KC.BM.P3A TV2_3 CFSG.KC.BM.Twin.prod 4370 0 0 TV2_2 GD
#kc_eval CFSG.KC.BM.P3A TV2_4 CFSG.KC.BM.Twin.prod 4370 0 0 TV2_3 GC
#kc_eval CFSG.KC.BM.P3A TV2_5 CFSG.KC.BM.Twin.prod 4370 0 0 TV2_4 GD
#kc_eval CFSG.KC.BM.P3A TV2_6 CFSG.KC.BM.Twin.prod 4370 0 0 TV2_5 GD
#kc_eval CFSG.KC.BM.P3A TV2_7 CFSG.KC.BM.Twin.prod 4370 0 0 TV2_6 GC
#kc_eval CFSG.KC.BM.P3A PU2_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TU2_7 TU2_7
#kc_eval CFSG.KC.BM.P3A PV2_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TV2_7 TV2_7
#kc_eval CFSG.KC.BM.P3A PV2_q2 CFSG.KC.BM.Twin.prod 4370 0 0 PV2_q1 PV2_q1
#kc_eval CFSG.KC.BM.P3A PV2_q3 CFSG.KC.BM.Twin.prod 4370 0 0 PV2_q2 PV2_q2
#kc_eval CFSG.KC.BM.P3A PV2_a0 CFSG.KC.BM.Twin.prod 4370 0 0 TV2_7 PV2_q1
#kc_eval CFSG.KC.BM.P3A PV2_a1 CFSG.KC.BM.Twin.prod 4370 0 0 PV2_a0 PV2_q2
#kc_eval CFSG.KC.BM.P3A PV2_a2 CFSG.KC.BM.Twin.prod 4370 0 0 PV2_a1 PV2_q3
#kc_eval CFSG.KC.BM.P3A QG2 CFSG.KC.BM.Twin.prod 4370 0 0 PU2_q1 PV2_a2
#kc_eval CFSG.KC.BM.P3A QGA2 CFSG.KC.BM.Twin.prod 4370 0 0 QG2 CFSG.KC.BM.Seeds.A1
