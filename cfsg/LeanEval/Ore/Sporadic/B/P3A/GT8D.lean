module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import LeanEval.Ore.Sporadic.B.P3A.TreeBaseD

#kc_eval CFSG.KC.BM.P3A TU8_2 CFSG.KC.BM.Twin.prod 4370 0 0 GD GC
#kc_eval CFSG.KC.BM.P3A TU8_3 CFSG.KC.BM.Twin.prod 4370 0 0 TU8_2 GD
#kc_eval CFSG.KC.BM.P3A TU8_4 CFSG.KC.BM.Twin.prod 4370 0 0 TU8_3 GD
#kc_eval CFSG.KC.BM.P3A TU8_5 CFSG.KC.BM.Twin.prod 4370 0 0 TU8_4 GD
#kc_eval CFSG.KC.BM.P3A TU8_6 CFSG.KC.BM.Twin.prod 4370 0 0 TU8_5 GD
#kc_eval CFSG.KC.BM.P3A TU8_7 CFSG.KC.BM.Twin.prod 4370 0 0 TU8_6 GD
#kc_eval CFSG.KC.BM.P3A TV8_2 CFSG.KC.BM.Twin.prod 4370 0 0 DI DI
#kc_eval CFSG.KC.BM.P3A TV8_3 CFSG.KC.BM.Twin.prod 4370 0 0 TV8_2 GD
#kc_eval CFSG.KC.BM.P3A TV8_4 CFSG.KC.BM.Twin.prod 4370 0 0 TV8_3 DI
#kc_eval CFSG.KC.BM.P3A TV8_5 CFSG.KC.BM.Twin.prod 4370 0 0 TV8_4 GC
#kc_eval CFSG.KC.BM.P3A TV8_6 CFSG.KC.BM.Twin.prod 4370 0 0 TV8_5 DI
#kc_eval CFSG.KC.BM.P3A PU8_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TU8_7 TU8_7
#kc_eval CFSG.KC.BM.P3A PU8_a0 CFSG.KC.BM.Twin.prod 4370 0 0 TU8_7 PU8_q1
#kc_eval CFSG.KC.BM.P3A PV8_q1 CFSG.KC.BM.Twin.prod 4370 0 0 TV8_6 TV8_6
#kc_eval CFSG.KC.BM.P3A PV8_q2 CFSG.KC.BM.Twin.prod 4370 0 0 PV8_q1 PV8_q1
#kc_eval CFSG.KC.BM.P3A PV8_q3 CFSG.KC.BM.Twin.prod 4370 0 0 PV8_q2 PV8_q2
#kc_eval CFSG.KC.BM.P3A PV8_a0 CFSG.KC.BM.Twin.prod 4370 0 0 TV8_6 PV8_q1
#kc_eval CFSG.KC.BM.P3A PV8_a1 CFSG.KC.BM.Twin.prod 4370 0 0 PV8_a0 PV8_q2
#kc_eval CFSG.KC.BM.P3A PV8_a2 CFSG.KC.BM.Twin.prod 4370 0 0 PV8_a1 PV8_q3
#kc_eval CFSG.KC.BM.P3A QG8 CFSG.KC.BM.Twin.prod 4370 0 0 PU8_a0 PV8_a2
#kc_eval CFSG.KC.BM.P3A QGA8 CFSG.KC.BM.Twin.prod 4370 0 0 QG8 CFSG.KC.BM.Seeds.A1
