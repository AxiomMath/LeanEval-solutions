module

import CFSG.Certificates.Kernel.BabyMonster.LoadFour
public import CFSG.Certificates.Kernel.BabyMonster.F2Four
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Data0
public import LeanEval.Ore.Sporadic.B.P5AOrd.Data2

#bm_mul4 CFSG.KC.BM.P5AOrd c_v1 CFSG.KC.BM.Seeds.A1 [CFSG.KC.BM.Seeds.A2] v1 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v2 v1 [CFSG.KC.BM.Seeds.A2] v2 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v3 v1 [v2] v3 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v4 v1 [v3] v4 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v5 v4 [v1] v5 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v6 v5 [v2] v6 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v7 v1 [v6] v7 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v8 v1 [v7] v8 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_G2 v8 [v6] G2 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v10 G2 [G2] v10 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v11 v10 [v10] v11 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v12 v11 [v11] v12 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v13 v10 [v11] v13 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v14 v13 [v12] v14 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v15 v4 [v5] v15 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v16 v15 [v15] v16 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v17 v16 [v16] v17 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v18 v17 [v17] v18 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v19 v18 [v18] v19 []
#bm_mul4 CFSG.KC.BM.P5AOrd c_v20 v15 [v19] v20 []
