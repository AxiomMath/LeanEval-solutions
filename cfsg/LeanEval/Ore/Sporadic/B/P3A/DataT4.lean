module

import CFSG.Certificates.Kernel.Common.Eval
meta import CFSG.Certificates.Kernel.BabyMonster.Twin
public import LeanEval.Ore.Sporadic.B.P3A.DataT3

#kc_eval CFSG.KC.BM.P3A m621 CFSG.KC.BM.Twin.prod 4370 0 0 m620 v11
#kc_eval CFSG.KC.BM.P3A m622 CFSG.KC.BM.Twin.prod 4370 0 0 A_2d m621
#kc_eval CFSG.KC.BM.P3A p623_q2 CFSG.KC.BM.Twin.prod 4370 0 0 m622 m622
#kc_eval CFSG.KC.BM.P3A p623_q4 CFSG.KC.BM.Twin.prod 4370 0 0 p623_q2 p623_q2
#kc_eval CFSG.KC.BM.P3A p623_a0 CFSG.KC.BM.Twin.prod 4370 0 0 m622 p623_q2
#kc_eval CFSG.KC.BM.P3A p623 CFSG.KC.BM.Twin.prod 4370 0 0 p623_a0 p623_q4
#kc_eval CFSG.KC.BM.P3A m624 CFSG.KC.BM.Twin.prod 4370 0 0 m621 v578
#kc_eval CFSG.KC.BM.P3A p625_q2 CFSG.KC.BM.Twin.prod 4370 0 0 m624 m624
#kc_eval CFSG.KC.BM.P3A p625_q4 CFSG.KC.BM.Twin.prod 4370 0 0 p625_q2 p625_q2
#kc_eval CFSG.KC.BM.P3A p625_q8 CFSG.KC.BM.Twin.prod 4370 0 0 p625_q4 p625_q4
#kc_eval CFSG.KC.BM.P3A p625_a0 CFSG.KC.BM.Twin.prod 4370 0 0 m624 p625_q4
#kc_eval CFSG.KC.BM.P3A p625 CFSG.KC.BM.Twin.prod 4370 0 0 p625_a0 p625_q8
#kc_eval CFSG.KC.BM.P3A m867 CFSG.KC.BM.Twin.prod 4370 0 0 m318 v11
#kc_eval CFSG.KC.BM.P3A m868 CFSG.KC.BM.Twin.prod 4370 0 0 m867 CFSG.KC.BM.Seeds.A2
#kc_eval CFSG.KC.BM.P3A m869 CFSG.KC.BM.Twin.prod 4370 0 0 m868 v11
#kc_eval CFSG.KC.BM.P3A m870 CFSG.KC.BM.Twin.prod 4370 0 0 m869 A_10c
#kc_eval CFSG.KC.BM.P3A m871 CFSG.KC.BM.Twin.prod 4370 0 0 m870 CFSG.KC.BM.Seeds.A2
#kc_eval CFSG.KC.BM.P3A m872 CFSG.KC.BM.Twin.prod 4370 0 0 m871 v11
#kc_eval CFSG.KC.BM.P3A m873 CFSG.KC.BM.Twin.prod 4370 0 0 m872 CFSG.KC.BM.Seeds.A2
#kc_eval CFSG.KC.BM.P3A m874 CFSG.KC.BM.Twin.prod 4370 0 0 m873 CFSG.KC.BM.Seeds.A1
#kc_eval CFSG.KC.BM.P3A m875 CFSG.KC.BM.Twin.prod 4370 0 0 m874 v11
#kc_eval CFSG.KC.BM.P3A m876 CFSG.KC.BM.Twin.prod 4370 0 0 m875 v11
#kc_eval CFSG.KC.BM.P3A m877 CFSG.KC.BM.Twin.prod 4370 0 0 A_10c m876
#kc_eval CFSG.KC.BM.P3A p878_q2 CFSG.KC.BM.Twin.prod 4370 0 0 m877 m877
