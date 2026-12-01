module

import CFSG.Certificates.Kernel.BabyMonster.LoadFour
public import CFSG.Certificates.Kernel.BabyMonster.F2Four
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Data0
public import LeanEval.Ore.Sporadic.B.P3A.GT10D

#bm_mul4 CFSG.KC.BM.P3A c_PV10_q1 TV10_6 [TV10_6] PV10_q1 []
#bm_mul4 CFSG.KC.BM.P3A c_PV10_q2 PV10_q1 [PV10_q1] PV10_q2 []
#bm_mul4 CFSG.KC.BM.P3A c_PV10_q3 PV10_q2 [PV10_q2] PV10_q3 []
#bm_mul4 CFSG.KC.BM.P3A c_PV10_a0 TV10_6 [PV10_q1] PV10_a0 []
#bm_mul4 CFSG.KC.BM.P3A c_PV10_a1 PV10_a0 [PV10_q2] PV10_a1 []
#bm_mul4 CFSG.KC.BM.P3A c_PV10_a2 PV10_a1 [PV10_q3] PV10_a2 []
#bm_mul4 CFSG.KC.BM.P3A c_QG10 PU10_a0 [PV10_a2] QG10 []
#bm_mul4 CFSG.KC.BM.P3A c_QGA10 QG10 [CFSG.KC.BM.Seeds.A1] QGA10 []
#bm_mul4 CFSG.KC.BM.P3A c_qA10 Q_2f [CFSG.KC.BM.Seeds.A1] QGA10 []
