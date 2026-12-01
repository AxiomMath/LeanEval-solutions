module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import LeanEval.Ore.Sporadic.B.P5ANn.Data4

#kc_eval CFSG.KC.BM.P5AR qi CFSG.KC.BM.Twin.inv 4370 0 0 CFSG.KC.BM.P5ANn.v65
#kc_eval CFSG.KC.BM.P5AR Ai CFSG.KC.BM.Twin.inv 4370 0 0 CFSG.KC.BM.P5ANn.A
#kc_eval CFSG.KC.BM.P5AR Bi CFSG.KC.BM.Twin.inv 4370 0 0 CFSG.KC.BM.P5ANn.B
#kc_eval CFSG.KC.BM.P5AR QA CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.P5ANn.v65 CFSG.KC.BM.P5ANn.A
#kc_eval CFSG.KC.BM.P5AR LL CFSG.KC.BM.Twin.prod 4370 0 0 QA qi
#kc_eval CFSG.KC.BM.P5AR a49 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.P5ANn.B Ai
#kc_eval CFSG.KC.BM.P5AR a48 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.P5ANn.B a49
#kc_eval CFSG.KC.BM.P5AR a47 CFSG.KC.BM.Twin.prod 4370 0 0 Ai a48
#kc_eval CFSG.KC.BM.P5AR a46 CFSG.KC.BM.Twin.prod 4370 0 0 Bi a47
#kc_eval CFSG.KC.BM.P5AR a45 CFSG.KC.BM.Twin.prod 4370 0 0 Ai a46
#kc_eval CFSG.KC.BM.P5AR a44 CFSG.KC.BM.Twin.prod 4370 0 0 CFSG.KC.BM.P5ANn.B a45
#kc_eval CFSG.KC.BM.P5AR a43 CFSG.KC.BM.Twin.prod 4370 0 0 Ai a44
#kc_eval CFSG.KC.BM.P5AR a42 CFSG.KC.BM.Twin.prod 4370 0 0 Bi a43
#kc_eval CFSG.KC.BM.P5AR a41 CFSG.KC.BM.Twin.prod 4370 0 0 Ai a42
#kc_eval CFSG.KC.BM.P5AR a40 CFSG.KC.BM.Twin.prod 4370 0 0 Bi a41
#kc_eval CFSG.KC.BM.P5AR a39 CFSG.KC.BM.Twin.prod 4370 0 0 Ai a40
