module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.Primes.Glue
public import LeanEval.Ore.Sporadic.B.Primes.Comm
public import LeanEval.Ore.Sporadic.B.P3A.SrFact
public import LeanEval.Ore.Sporadic.B.P3A.GWords
public import LeanEval.Ore.Sporadic.B.P3A.SrG0F
public import LeanEval.Ore.Sporadic.B.P3A.SrGUC0
public import LeanEval.Ore.Sporadic.B.P3A.SrGUC1
public import LeanEval.Ore.Sporadic.B.P3A.SrGUC2
public import LeanEval.Ore.Sporadic.B.P3A.SrGUC3
public import LeanEval.Ore.Sporadic.B.P3A.SrGUC4
public import LeanEval.Ore.Sporadic.B.P3A.SrGUC5
public import LeanEval.Ore.Sporadic.B.P3A.SrGUC6
public import LeanEval.Ore.Sporadic.B.P3A.SrGUC7
public import LeanEval.Ore.Sporadic.B.P3A.SrGUC8
public import LeanEval.Ore.Sporadic.B.P3A.SrGUC9
public import LeanEval.Ore.Sporadic.B.P3A.SrGUW

public section

namespace CFSG.LeanEval.Ore.P3AGR

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.KC.BM.P3AR CFSG.LeanEval.Ore.P3AG CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CFSG.LeanEval.Ore.P3A

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wp_U3 : bMat (wordProd (img2 gC gB) gU3) = stripMat U3_29 := by
  refine wordProd_chain bMat (img2 gC gB) LCb hLCb gU3 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat CI | 2 => stripMat U3_2 | 3 => stripMat U3_3 | 4 => stripMat U3_4 | 5 => stripMat U3_5 | 6 => stripMat U3_6 | 7 => stripMat U3_7 | 8 => stripMat U3_8 | 9 => stripMat U3_9 | 10 => stripMat U3_10 | 11 => stripMat U3_11 | 12 => stripMat U3_12 | 13 => stripMat U3_13 | 14 => stripMat U3_14 | 15 => stripMat U3_15 | 16 => stripMat U3_16 | 17 => stripMat U3_17 | 18 => stripMat U3_18 | 19 => stripMat U3_19 | 20 => stripMat U3_20 | 21 => stripMat U3_21 | 22 => stripMat U3_22 | 23 => stripMat U3_23 | 24 => stripMat U3_24 | 25 => stripMat U3_25 | 26 => stripMat U3_26 | 27 => stripMat U3_27 | 28 => stripMat U3_28 | 29 => stripMat U3_29 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 29 := by
    have : (gU3).length = 29 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_CI wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_2 69)).symm
  · exact (mul1 wf_U3_2 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_3 69)).symm
  · exact (mul1 wf_U3_3 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_4 69)).symm
  · exact (mul1 wf_U3_4 wf_CI (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_5 69)).symm
  · exact (mul1 wf_U3_5 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_6 69)).symm
  · exact (mul1 wf_U3_6 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_7 69)).symm
  · exact (mul1 wf_U3_7 wf_CI (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_8 69)).symm
  · exact (mul1 wf_U3_8 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_9 69)).symm
  · exact (mul1 wf_U3_9 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_10 69)).symm
  · exact (mul1 wf_U3_10 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_11 69)).symm
  · exact (mul1 wf_U3_11 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_12 69)).symm
  · exact (mul1 wf_U3_12 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_13 69)).symm
  · exact (mul1 wf_U3_13 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_14 69)).symm
  · exact (mul1 wf_U3_14 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_15 69)).symm
  · exact (mul1 wf_U3_15 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_16 69)).symm
  · exact (mul1 wf_U3_16 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_17 69)).symm
  · exact (mul1 wf_U3_17 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_18 69)).symm
  · exact (mul1 wf_U3_18 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_19 69)).symm
  · exact (mul1 wf_U3_19 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_20 69)).symm
  · exact (mul1 wf_U3_20 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_21 69)).symm
  · exact (mul1 wf_U3_21 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_22 69)).symm
  · exact (mul1 wf_U3_22 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_23 69)).symm
  · exact (mul1 wf_U3_23 wf_BI (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_24 69)).symm
  · exact (mul1 wf_U3_24 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_25 69)).symm
  · exact (mul1 wf_U3_25 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_26 69)).symm
  · exact (mul1 wf_U3_26 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_27 69)).symm
  · exact (mul1 wf_U3_27 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_28 69)).symm
  · exact (mul1 wf_U3_28 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U3_29 69)).symm
theorem wp_U4 : bMat (wordProd (img2 gC gB) gU4) = stripMat U4_155 := by
  refine wordProd_chain bMat (img2 gC gB) LCb hLCb gU4 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat v142 | 2 => stripMat U4_2 | 3 => stripMat U4_3 | 4 => stripMat U4_4 | 5 => stripMat U4_5 | 6 => stripMat U4_6 | 7 => stripMat U4_7 | 8 => stripMat U4_8 | 9 => stripMat U4_9 | 10 => stripMat U4_10 | 11 => stripMat U4_11 | 12 => stripMat U4_12 | 13 => stripMat U4_13 | 14 => stripMat U4_14 | 15 => stripMat U4_15 | 16 => stripMat U4_16 | 17 => stripMat U4_17 | 18 => stripMat U4_18 | 19 => stripMat U4_19 | 20 => stripMat U4_20 | 21 => stripMat U4_21 | 22 => stripMat U4_22 | 23 => stripMat U4_23 | 24 => stripMat U4_24 | 25 => stripMat U4_25 | 26 => stripMat U4_26 | 27 => stripMat U4_27 | 28 => stripMat U4_28 | 29 => stripMat U4_29 | 30 => stripMat U4_30 | 31 => stripMat U4_31 | 32 => stripMat U4_32 | 33 => stripMat U4_33 | 34 => stripMat U4_34 | 35 => stripMat U4_35 | 36 => stripMat U4_36 | 37 => stripMat U4_37 | 38 => stripMat U4_38 | 39 => stripMat U4_39 | 40 => stripMat U4_40 | 41 => stripMat U4_41 | 42 => stripMat U4_42 | 43 => stripMat U4_43 | 44 => stripMat U4_44 | 45 => stripMat U4_45 | 46 => stripMat U4_46 | 47 => stripMat U4_47 | 48 => stripMat U4_48 | 49 => stripMat U4_49 | 50 => stripMat U4_50 | 51 => stripMat U4_51 | 52 => stripMat U4_52 | 53 => stripMat U4_53 | 54 => stripMat U4_54 | 55 => stripMat U4_55 | 56 => stripMat U4_56 | 57 => stripMat U4_57 | 58 => stripMat U4_58 | 59 => stripMat U4_59 | 60 => stripMat U4_60 | 61 => stripMat U4_61 | 62 => stripMat U4_62 | 63 => stripMat U4_63 | 64 => stripMat U4_64 | 65 => stripMat U4_65 | 66 => stripMat U4_66 | 67 => stripMat U4_67 | 68 => stripMat U4_68 | 69 => stripMat U4_69 | 70 => stripMat U4_70 | 71 => stripMat U4_71 | 72 => stripMat U4_72 | 73 => stripMat U4_73 | 74 => stripMat U4_74 | 75 => stripMat U4_75 | 76 => stripMat U4_76 | 77 => stripMat U4_77 | 78 => stripMat U4_78 | 79 => stripMat U4_79 | 80 => stripMat U4_80 | 81 => stripMat U4_81 | 82 => stripMat U4_82 | 83 => stripMat U4_83 | 84 => stripMat U4_84 | 85 => stripMat U4_85 | 86 => stripMat U4_86 | 87 => stripMat U4_87 | 88 => stripMat U4_88 | 89 => stripMat U4_89 | 90 => stripMat U4_90 | 91 => stripMat U4_91 | 92 => stripMat U4_92 | 93 => stripMat U4_93 | 94 => stripMat U4_94 | 95 => stripMat U4_95 | 96 => stripMat U4_96 | 97 => stripMat U4_97 | 98 => stripMat U4_98 | 99 => stripMat U4_99 | 100 => stripMat U4_100 | 101 => stripMat U4_101 | 102 => stripMat U4_102 | 103 => stripMat U4_103 | 104 => stripMat U4_104 | 105 => stripMat U4_105 | 106 => stripMat U4_106 | 107 => stripMat U4_107 | 108 => stripMat U4_108 | 109 => stripMat U4_109 | 110 => stripMat U4_110 | 111 => stripMat U4_111 | 112 => stripMat U4_112 | 113 => stripMat U4_113 | 114 => stripMat U4_114 | 115 => stripMat U4_115 | 116 => stripMat U4_116 | 117 => stripMat U4_117 | 118 => stripMat U4_118 | 119 => stripMat U4_119 | 120 => stripMat U4_120 | 121 => stripMat U4_121 | 122 => stripMat U4_122 | 123 => stripMat U4_123 | 124 => stripMat U4_124 | 125 => stripMat U4_125 | 126 => stripMat U4_126 | 127 => stripMat U4_127 | 128 => stripMat U4_128 | 129 => stripMat U4_129 | 130 => stripMat U4_130 | 131 => stripMat U4_131 | 132 => stripMat U4_132 | 133 => stripMat U4_133 | 134 => stripMat U4_134 | 135 => stripMat U4_135 | 136 => stripMat U4_136 | 137 => stripMat U4_137 | 138 => stripMat U4_138 | 139 => stripMat U4_139 | 140 => stripMat U4_140 | 141 => stripMat U4_141 | 142 => stripMat U4_142 | 143 => stripMat U4_143 | 144 => stripMat U4_144 | 145 => stripMat U4_145 | 146 => stripMat U4_146 | 147 => stripMat U4_147 | 148 => stripMat U4_148 | 149 => stripMat U4_149 | 150 => stripMat U4_150 | 151 => stripMat U4_151 | 152 => stripMat U4_152 | 153 => stripMat U4_153 | 154 => stripMat U4_154 | 155 => stripMat U4_155 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 155 := by
    have : (gU4).length = 155 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_v142 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_2 69)).symm
  · exact (mul1 wf_U4_2 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_3 69)).symm
  · exact (mul1 wf_U4_3 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_4 69)).symm
  · exact (mul1 wf_U4_4 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_5 69)).symm
  · exact (mul1 wf_U4_5 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_6 69)).symm
  · exact (mul1 wf_U4_6 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_7 69)).symm
  · exact (mul1 wf_U4_7 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_8 69)).symm
  · exact (mul1 wf_U4_8 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_9 69)).symm
  · exact (mul1 wf_U4_9 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_10 69)).symm
  · exact (mul1 wf_U4_10 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_11 69)).symm
  · exact (mul1 wf_U4_11 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_12 69)).symm
  · exact (mul1 wf_U4_12 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_13 69)).symm
  · exact (mul1 wf_U4_13 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_14 69)).symm
  · exact (mul1 wf_U4_14 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_15 69)).symm
  · exact (mul1 wf_U4_15 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_16 69)).symm
  · exact (mul1 wf_U4_16 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_17 69)).symm
  · exact (mul1 wf_U4_17 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_18 69)).symm
  · exact (mul1 wf_U4_18 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_19 69)).symm
  · exact (mul1 wf_U4_19 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_20 69)).symm
  · exact (mul1 wf_U4_20 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_21 69)).symm
  · exact (mul1 wf_U4_21 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_22 69)).symm
  · exact (mul1 wf_U4_22 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_23 69)).symm
  · exact (mul1 wf_U4_23 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_24 69)).symm
  · exact (mul1 wf_U4_24 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_25 69)).symm
  · exact (mul1 wf_U4_25 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_26 69)).symm
  · exact (mul1 wf_U4_26 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_27 69)).symm
  · exact (mul1 wf_U4_27 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_28 69)).symm
  · exact (mul1 wf_U4_28 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_29 69)).symm
  · exact (mul1 wf_U4_29 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_30 69)).symm
  · exact (mul1 wf_U4_30 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_31 69)).symm
  · exact (mul1 wf_U4_31 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_32 69)).symm
  · exact (mul1 wf_U4_32 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_33 69)).symm
  · exact (mul1 wf_U4_33 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_34 69)).symm
  · exact (mul1 wf_U4_34 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_35 69)).symm
  · exact (mul1 wf_U4_35 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_36 69)).symm
  · exact (mul1 wf_U4_36 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_37 69)).symm
  · exact (mul1 wf_U4_37 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_38 69)).symm
  · exact (mul1 wf_U4_38 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_39 69)).symm
  · exact (mul1 wf_U4_39 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_40 69)).symm
  · exact (mul1 wf_U4_40 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_41 69)).symm
  · exact (mul1 wf_U4_41 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_42 69)).symm
  · exact (mul1 wf_U4_42 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_43 69)).symm
  · exact (mul1 wf_U4_43 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_44 69)).symm
  · exact (mul1 wf_U4_44 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_45 69)).symm
  · exact (mul1 wf_U4_45 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_46 69)).symm
  · exact (mul1 wf_U4_46 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_47 69)).symm
  · exact (mul1 wf_U4_47 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_48 69)).symm
  · exact (mul1 wf_U4_48 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_49 69)).symm
  · exact (mul1 wf_U4_49 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_50 69)).symm
  · exact (mul1 wf_U4_50 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_51 69)).symm
  · exact (mul1 wf_U4_51 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_52 69)).symm
  · exact (mul1 wf_U4_52 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_53 69)).symm
  · exact (mul1 wf_U4_53 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_54 69)).symm
  · exact (mul1 wf_U4_54 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_55 69)).symm
  · exact (mul1 wf_U4_55 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_56 69)).symm
  · exact (mul1 wf_U4_56 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_57 69)).symm
  · exact (mul1 wf_U4_57 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_58 69)).symm
  · exact (mul1 wf_U4_58 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_59 69)).symm
  · exact (mul1 wf_U4_59 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_60 69)).symm
  · exact (mul1 wf_U4_60 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_61 69)).symm
  · exact (mul1 wf_U4_61 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_62 69)).symm
  · exact (mul1 wf_U4_62 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_63 69)).symm
  · exact (mul1 wf_U4_63 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_64 69)).symm
  · exact (mul1 wf_U4_64 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_65 69)).symm
  · exact (mul1 wf_U4_65 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_66 69)).symm
  · exact (mul1 wf_U4_66 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_67 69)).symm
  · exact (mul1 wf_U4_67 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_68 69)).symm
  · exact (mul1 wf_U4_68 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_69 69)).symm
  · exact (mul1 wf_U4_69 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_70 69)).symm
  · exact (mul1 wf_U4_70 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_71 69)).symm
  · exact (mul1 wf_U4_71 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_72 69)).symm
  · exact (mul1 wf_U4_72 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_73 69)).symm
  · exact (mul1 wf_U4_73 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_74 69)).symm
  · exact (mul1 wf_U4_74 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_75 69)).symm
  · exact (mul1 wf_U4_75 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_76 69)).symm
  · exact (mul1 wf_U4_76 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_77 69)).symm
  · exact (mul1 wf_U4_77 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_78 69)).symm
  · exact (mul1 wf_U4_78 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_79 69)).symm
  · exact (mul1 wf_U4_79 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_80 69)).symm
  · exact (mul1 wf_U4_80 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_81 69)).symm
  · exact (mul1 wf_U4_81 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_82 69)).symm
  · exact (mul1 wf_U4_82 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_83 69)).symm
  · exact (mul1 wf_U4_83 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_84 69)).symm
  · exact (mul1 wf_U4_84 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_85 69)).symm
  · exact (mul1 wf_U4_85 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_86 69)).symm
  · exact (mul1 wf_U4_86 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_87 69)).symm
  · exact (mul1 wf_U4_87 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_88 69)).symm
  · exact (mul1 wf_U4_88 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_89 69)).symm
  · exact (mul1 wf_U4_89 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_90 69)).symm
  · exact (mul1 wf_U4_90 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_91 69)).symm
  · exact (mul1 wf_U4_91 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_92 69)).symm
  · exact (mul1 wf_U4_92 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_93 69)).symm
  · exact (mul1 wf_U4_93 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_94 69)).symm
  · exact (mul1 wf_U4_94 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_95 69)).symm
  · exact (mul1 wf_U4_95 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_96 69)).symm
  · exact (mul1 wf_U4_96 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_97 69)).symm
  · exact (mul1 wf_U4_97 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_98 69)).symm
  · exact (mul1 wf_U4_98 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_99 69)).symm
  · exact (mul1 wf_U4_99 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_100 69)).symm
  · exact (mul1 wf_U4_100 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_101 69)).symm
  · exact (mul1 wf_U4_101 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_102 69)).symm
  · exact (mul1 wf_U4_102 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_103 69)).symm
  · exact (mul1 wf_U4_103 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_104 69)).symm
  · exact (mul1 wf_U4_104 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_105 69)).symm
  · exact (mul1 wf_U4_105 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_106 69)).symm
  · exact (mul1 wf_U4_106 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_107 69)).symm
  · exact (mul1 wf_U4_107 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_108 69)).symm
  · exact (mul1 wf_U4_108 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_109 69)).symm
  · exact (mul1 wf_U4_109 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_110 69)).symm
  · exact (mul1 wf_U4_110 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_111 69)).symm
  · exact (mul1 wf_U4_111 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_112 69)).symm
  · exact (mul1 wf_U4_112 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_113 69)).symm
  · exact (mul1 wf_U4_113 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_114 69)).symm
  · exact (mul1 wf_U4_114 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_115 69)).symm
  · exact (mul1 wf_U4_115 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_116 69)).symm
  · exact (mul1 wf_U4_116 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_117 69)).symm
  · exact (mul1 wf_U4_117 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_118 69)).symm
  · exact (mul1 wf_U4_118 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_119 69)).symm
  · exact (mul1 wf_U4_119 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_120 69)).symm
  · exact (mul1 wf_U4_120 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_121 69)).symm
  · exact (mul1 wf_U4_121 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_122 69)).symm
  · exact (mul1 wf_U4_122 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_123 69)).symm
  · exact (mul1 wf_U4_123 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_124 69)).symm
  · exact (mul1 wf_U4_124 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_125 69)).symm
  · exact (mul1 wf_U4_125 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_126 69)).symm
  · exact (mul1 wf_U4_126 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_127 69)).symm
  · exact (mul1 wf_U4_127 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_128 69)).symm
  · exact (mul1 wf_U4_128 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_129 69)).symm
  · exact (mul1 wf_U4_129 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_130 69)).symm
  · exact (mul1 wf_U4_130 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_131 69)).symm
  · exact (mul1 wf_U4_131 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_132 69)).symm
  · exact (mul1 wf_U4_132 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_133 69)).symm
  · exact (mul1 wf_U4_133 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_134 69)).symm
  · exact (mul1 wf_U4_134 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_135 69)).symm
  · exact (mul1 wf_U4_135 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_136 69)).symm
  · exact (mul1 wf_U4_136 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_137 69)).symm
  · exact (mul1 wf_U4_137 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_138 69)).symm
  · exact (mul1 wf_U4_138 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_139 69)).symm
  · exact (mul1 wf_U4_139 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_140 69)).symm
  · exact (mul1 wf_U4_140 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_141 69)).symm
  · exact (mul1 wf_U4_141 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_142 69)).symm
  · exact (mul1 wf_U4_142 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_143 69)).symm
  · exact (mul1 wf_U4_143 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_144 69)).symm
  · exact (mul1 wf_U4_144 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_145 69)).symm
  · exact (mul1 wf_U4_145 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_146 69)).symm
  · exact (mul1 wf_U4_146 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_147 69)).symm
  · exact (mul1 wf_U4_147 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_148 69)).symm
  · exact (mul1 wf_U4_148 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_149 69)).symm
  · exact (mul1 wf_U4_149 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_150 69)).symm
  · exact (mul1 wf_U4_150 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_151 69)).symm
  · exact (mul1 wf_U4_151 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_152 69)).symm
  · exact (mul1 wf_U4_152 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_153 69)).symm
  · exact (mul1 wf_U4_153 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_154 69)).symm
  · exact (mul1 wf_U4_154 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_U4_155 69)).symm

theorem conj_u3 : gD * gC * gD⁻¹ = wordProd (img2 gC gB) gU3 := by
  apply bMat_injective
  rw [wp_U3, map_mul, map_mul, vD, vC, vDI, mul1 (C := DC) wf_v168 wf_v142 (by bm_strips4 CFSG.KC.BM.P3AR.c_DC 69)]
  exact mul1 (C := U3_29) wf_DC wf_DI (by bm_strips4 CFSG.KC.BM.P3AR.c_conj3 69)

theorem conj_u4 : gD * gB * gD⁻¹ = wordProd (img2 gC gB) gU4 := by
  apply bMat_injective
  rw [wp_U4, map_mul, map_mul, vD, vB, vDI, mul1 (C := DBb) wf_v168 wf_BW_13 (by bm_strips4 CFSG.KC.BM.P3AR.c_DBb 69)]
  exact mul1 (C := U4_155) wf_DBb wf_DI (by bm_strips4 CFSG.KC.BM.P3AR.c_conj4 69)

end CFSG.LeanEval.Ore.P3AGR
