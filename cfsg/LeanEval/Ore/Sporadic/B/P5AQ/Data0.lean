module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import LeanEval.Ore.Sporadic.B.P5ANn.Data4

#kc_eval CFSG.KC.BM.P5AQ qi CFSG.KC.BM.Twin.inv 4370 0 0 CFSG.KC.BM.P5ANn.v65
#kc_eval CFSG.KC.BM.P5AQ Ai CFSG.KC.BM.Twin.inv 4370 0 0 CFSG.KC.BM.P5ANn.A
#kc_eval CFSG.KC.BM.P5AQ Bi CFSG.KC.BM.Twin.inv 4370 0 0 CFSG.KC.BM.P5ANn.B
#kc_eval CFSG.KC.BM.P5AQ QB CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.P5ANn.v65 CFSG.KC.BM.P5ANn.B
#kc_eval CFSG.KC.BM.P5AQ LL CFSG.KC.BM.Twin.prod 4370 0 0 QB qi
#kc_eval CFSG.KC.BM.P5AQ a37 CFSG.KC.BM.Twin.prod 4370 0 0 Bi CFSG.KC.BM.P5ANn.A
#kc_eval CFSG.KC.BM.P5AQ a36 CFSG.KC.BM.Twin.prod 4370 0 0 Bi a37
#kc_eval CFSG.KC.BM.P5AQ a35 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.P5ANn.A a36
#kc_eval CFSG.KC.BM.P5AQ a34 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.P5ANn.B a35
#kc_eval CFSG.KC.BM.P5AQ a33 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.P5ANn.B a34
#kc_eval CFSG.KC.BM.P5AQ a32 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.P5ANn.A a33
#kc_eval CFSG.KC.BM.P5AQ a31 CFSG.KC.BM.Twin.prod 4370 0 0 Bi a32
#kc_eval CFSG.KC.BM.P5AQ a30 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.P5ANn.A a31
#kc_eval CFSG.KC.BM.P5AQ a29 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.P5ANn.B a30
#kc_eval CFSG.KC.BM.P5AQ a28 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.P5ANn.A a29
#kc_eval CFSG.KC.BM.P5AQ a27 CFSG.KC.BM.Twin.prod 4370 0 0 Bi a28
