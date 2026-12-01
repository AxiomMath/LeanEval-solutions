module

import CFSG.Certificates.Kernel.BabyMonster.LoadFour
public import CFSG.Certificates.Kernel.BabyMonster.F2Four
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Data0
public import LeanEval.Ore.Sporadic.B.P3A.GT12D

#bm_mul4 CFSG.KC.BM.P3A c_PV12_q1 TV12_13 [TV12_13] PV12_q1 []
#bm_mul4 CFSG.KC.BM.P3A c_PV12_q2 PV12_q1 [PV12_q1] PV12_q2 []
#bm_mul4 CFSG.KC.BM.P3A c_PV12_a0 TV12_13 [PV12_q1] PV12_a0 []
#bm_mul4 CFSG.KC.BM.P3A c_PV12_a1 PV12_a0 [PV12_q2] PV12_a1 []
#bm_mul4 CFSG.KC.BM.P3A c_QG12 PU12_a0 [PV12_a1] QG12 []
#bm_mul4 CFSG.KC.BM.P3A c_QGA12 QG12 [CFSG.KC.BM.Seeds.A1] QGA12 []
#bm_mul4 CFSG.KC.BM.P3A c_qA12 Q_8h [CFSG.KC.BM.Seeds.A1] QGA12 []
