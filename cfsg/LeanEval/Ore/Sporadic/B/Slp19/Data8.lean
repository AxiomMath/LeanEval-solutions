module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import LeanEval.Ore.Sporadic.B.Slp19.Data7

#kc_eval CFSG.KC.BM.S19 v161 CFSG.KC.BM.Twin.inv 4370 0 0 A
#kc_eval CFSG.KC.BM.S19 v162 CFSG.KC.BM.Twin.inv 4370 0 0 B
#kc_eval CFSG.KC.BM.S19 v163 CFSG.KC.BM.Twin.prod 4370 0 0 v161 v162
#kc_eval CFSG.KC.BM.S19 v164 CFSG.KC.BM.Twin.prod 4370 0 0 A B
#kc_eval CFSG.KC.BM.S19 W CFSG.KC.BM.Twin.prod 4370 0 0 v163 v164
