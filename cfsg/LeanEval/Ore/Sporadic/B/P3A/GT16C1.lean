module

import CFSG.Certificates.Kernel.BabyMonster.LoadFour
public import CFSG.Certificates.Kernel.BabyMonster.F2Four
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Data0
public import LeanEval.Ore.Sporadic.B.P3A.GT16D

#bm_mul4 CFSG.KC.BM.P3A c_TV16_11 TV16_10 [DI] TV16_11 []
#bm_mul4 CFSG.KC.BM.P3A c_TV16_12 TV16_11 [DI] TV16_12 []
#bm_mul4 CFSG.KC.BM.P3A c_PU16_q1 TU16_12 [TU16_12] PU16_q1 []
#bm_mul4 CFSG.KC.BM.P3A c_PU16_a0 TU16_12 [PU16_q1] PU16_a0 []
#bm_mul4 CFSG.KC.BM.P3A c_PV16_q1 TV16_12 [TV16_12] PV16_q1 []
#bm_mul4 CFSG.KC.BM.P3A c_PV16_q2 PV16_q1 [PV16_q1] PV16_q2 []
#bm_mul4 CFSG.KC.BM.P3A c_PV16_a0 TV16_12 [PV16_q1] PV16_a0 []
#bm_mul4 CFSG.KC.BM.P3A c_PV16_a1 PV16_a0 [PV16_q2] PV16_a1 []
#bm_mul4 CFSG.KC.BM.P3A c_QG16 PU16_a0 [PV16_a1] QG16 []
#bm_mul4 CFSG.KC.BM.P3A c_QGA16 QG16 [CFSG.KC.BM.Seeds.A1] QGA16 []
#bm_mul4 CFSG.KC.BM.P3A c_qA16 Q_14b [CFSG.KC.BM.Seeds.A1] QGA16 []
