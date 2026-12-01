module

import CFSG.Certificates.Kernel.BabyMonster.LoadFour
public import CFSG.Certificates.Kernel.BabyMonster.F2Four
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Data0
public import LeanEval.Ore.Sporadic.B.P3A.GT11D

#bm_mul4 CFSG.KC.BM.P3A c_PV11_q1 TV11_12 [TV11_12] PV11_q1 []
#bm_mul4 CFSG.KC.BM.P3A c_PV11_q2 PV11_q1 [PV11_q1] PV11_q2 []
#bm_mul4 CFSG.KC.BM.P3A c_PV11_a0 TV11_12 [PV11_q1] PV11_a0 []
#bm_mul4 CFSG.KC.BM.P3A c_PV11_a1 PV11_a0 [PV11_q2] PV11_a1 []
#bm_mul4 CFSG.KC.BM.P3A c_QG11 PU11_a0 [PV11_a1] QG11 []
#bm_mul4 CFSG.KC.BM.P3A c_QGA11 QG11 [CFSG.KC.BM.Seeds.A1] QGA11 []
#bm_mul4 CFSG.KC.BM.P3A c_qA11 Q_4j [CFSG.KC.BM.Seeds.A1] QGA11 []
