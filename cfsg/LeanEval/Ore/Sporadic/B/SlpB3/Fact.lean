module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.Primes.Comm
public import LeanEval.Ore.Sporadic.B.SlpB3.Regs
public import LeanEval.Ore.Sporadic.B.SlpB3.FWf
public import LeanEval.Ore.Sporadic.B.SlpB3.FCheck0
public import LeanEval.Ore.Sporadic.B.SlpB3.FCheck1
public import LeanEval.Ore.Sporadic.B.SlpB3.FCheck2
public import LeanEval.Ore.Sporadic.B.SlpB3.FCheck3
public import LeanEval.Ore.Sporadic.B.SlpB3.FCheck4
public import LeanEval.Ore.Sporadic.B.SlpB3.FCheck5
public import LeanEval.Ore.Sporadic.B.SlpB3.FCheck6
public import LeanEval.Ore.Sporadic.B.SlpB3.FCheck7
public import LeanEval.Ore.Sporadic.B.SlpB3.FCheck8
public import LeanEval.Ore.Sporadic.B.SlpB3.FCheck9
public import LeanEval.Ore.Sporadic.B3B.H5Mk

public section

namespace CFSG.LeanEval.Ore.SlpB3

open CFSG.KC.BM CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.B3B

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

theorem one1 {A B : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A idStrips) : stripMat A * stripMat B = 1 := by
  simpa using stripMat_mul_eq_one (Ws := [B]) (by simp [hB]) hA h

theorem ne1 {A : List Nat} (hA : wfMat A = true)
    (h : notB (Nat.beq (A.getD 0 0) (idS 0)) = true) : stripMat A ≠ 1 :=
  stripMat_ne_one_of_strip hA (by norm_num) h

theorem e_c_Xs0 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.X0 = stripMat CFSG.KC.BM.SB3.Xs0 :=
  mul1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_X0 (by bm_strips4 CFSG.KC.BM.SB3.c_Xs0 69)
theorem e_c_Xcube0 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.Xs0 = 1 :=
  one1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_Xs0 (by bm_strips4 CFSG.KC.BM.SB3.c_Xcube0 69)
theorem e_c_Xs1 : stripMat CFSG.KC.BM.SB3.X1 * stripMat CFSG.KC.BM.SB3.X1 = stripMat CFSG.KC.BM.SB3.Xs1 :=
  mul1 CFSG.KC.BM.SB3.wf_X1 CFSG.KC.BM.SB3.wf_X1 (by bm_strips4 CFSG.KC.BM.SB3.c_Xs1 69)
theorem e_c_Xcube1 : stripMat CFSG.KC.BM.SB3.X1 * stripMat CFSG.KC.BM.SB3.Xs1 = 1 :=
  one1 CFSG.KC.BM.SB3.wf_X1 CFSG.KC.BM.SB3.wf_Xs1 (by bm_strips4 CFSG.KC.BM.SB3.c_Xcube1 69)
theorem e_c_Xs2 : stripMat CFSG.KC.BM.SB3.X2 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.Xs2 :=
  mul1 CFSG.KC.BM.SB3.wf_X2 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_Xs2 69)
theorem e_c_Xcube2 : stripMat CFSG.KC.BM.SB3.X2 * stripMat CFSG.KC.BM.SB3.Xs2 = 1 :=
  one1 CFSG.KC.BM.SB3.wf_X2 CFSG.KC.BM.SB3.wf_Xs2 (by bm_strips4 CFSG.KC.BM.SB3.c_Xcube2 69)
theorem e_c_Xs3 : stripMat CFSG.KC.BM.SB3.X3 * stripMat CFSG.KC.BM.SB3.X3 = stripMat CFSG.KC.BM.SB3.Xs3 :=
  mul1 CFSG.KC.BM.SB3.wf_X3 CFSG.KC.BM.SB3.wf_X3 (by bm_strips4 CFSG.KC.BM.SB3.c_Xs3 69)
theorem e_c_Xcube3 : stripMat CFSG.KC.BM.SB3.X3 * stripMat CFSG.KC.BM.SB3.Xs3 = 1 :=
  one1 CFSG.KC.BM.SB3.wf_X3 CFSG.KC.BM.SB3.wf_Xs3 (by bm_strips4 CFSG.KC.BM.SB3.c_Xcube3 69)
theorem e_c_Xs4 : stripMat CFSG.KC.BM.SB3.X4 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.Xs4 :=
  mul1 CFSG.KC.BM.SB3.wf_X4 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_Xs4 69)
theorem e_c_Xcube4 : stripMat CFSG.KC.BM.SB3.X4 * stripMat CFSG.KC.BM.SB3.Xs4 = 1 :=
  one1 CFSG.KC.BM.SB3.wf_X4 CFSG.KC.BM.SB3.wf_Xs4 (by bm_strips4 CFSG.KC.BM.SB3.c_Xcube4 69)
theorem e_c_Xs5 : stripMat CFSG.KC.BM.SB3.X5 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.Xs5 :=
  mul1 CFSG.KC.BM.SB3.wf_X5 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_Xs5 69)
theorem e_c_Xcube5 : stripMat CFSG.KC.BM.SB3.X5 * stripMat CFSG.KC.BM.SB3.Xs5 = 1 :=
  one1 CFSG.KC.BM.SB3.wf_X5 CFSG.KC.BM.SB3.wf_Xs5 (by bm_strips4 CFSG.KC.BM.SB3.c_Xcube5 69)
theorem e_c_Xs6 : stripMat CFSG.KC.BM.SB3.X6 * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.Xs6 :=
  mul1 CFSG.KC.BM.SB3.wf_X6 CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_Xs6 69)
theorem e_c_Xcube6 : stripMat CFSG.KC.BM.SB3.X6 * stripMat CFSG.KC.BM.SB3.Xs6 = 1 :=
  one1 CFSG.KC.BM.SB3.wf_X6 CFSG.KC.BM.SB3.wf_Xs6 (by bm_strips4 CFSG.KC.BM.SB3.c_Xcube6 69)
theorem e_c_Xs7 : stripMat CFSG.KC.BM.SB3.X7 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.Xs7 :=
  mul1 CFSG.KC.BM.SB3.wf_X7 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_Xs7 69)
theorem e_c_Xcube7 : stripMat CFSG.KC.BM.SB3.X7 * stripMat CFSG.KC.BM.SB3.Xs7 = 1 :=
  one1 CFSG.KC.BM.SB3.wf_X7 CFSG.KC.BM.SB3.wf_Xs7 (by bm_strips4 CFSG.KC.BM.SB3.c_Xcube7 69)
theorem e_c_T2 : stripMat CFSG.KC.BM.SB3.T * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.T2 :=
  mul1 CFSG.KC.BM.SB3.wf_T CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_T2 69)
theorem e_c_Tcube : stripMat CFSG.KC.BM.SB3.T * stripMat CFSG.KC.BM.SB3.T2 = 1 :=
  one1 CFSG.KC.BM.SB3.wf_T CFSG.KC.BM.SB3.wf_T2 (by bm_strips4 CFSG.KC.BM.SB3.c_Tcube 69)
theorem e_c_TX0 : stripMat CFSG.KC.BM.SB3.T * stripMat CFSG.KC.BM.SB3.X0 = stripMat CFSG.KC.BM.SB3.TX0 :=
  mul1 CFSG.KC.BM.SB3.wf_T CFSG.KC.BM.SB3.wf_X0 (by bm_strips4 CFSG.KC.BM.SB3.c_TX0 69)
theorem e_c_XT0 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.TX0 :=
  mul1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_XT0 69)
theorem e_c_TX1 : stripMat CFSG.KC.BM.SB3.T * stripMat CFSG.KC.BM.SB3.X1 = stripMat CFSG.KC.BM.SB3.TX1 :=
  mul1 CFSG.KC.BM.SB3.wf_T CFSG.KC.BM.SB3.wf_X1 (by bm_strips4 CFSG.KC.BM.SB3.c_TX1 69)
theorem e_c_XT1 : stripMat CFSG.KC.BM.SB3.X1 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.TX1 :=
  mul1 CFSG.KC.BM.SB3.wf_X1 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_XT1 69)
theorem e_c_TX2 : stripMat CFSG.KC.BM.SB3.T * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.TX2 :=
  mul1 CFSG.KC.BM.SB3.wf_T CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_TX2 69)
theorem e_c_XT2 : stripMat CFSG.KC.BM.SB3.X2 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.TX2 :=
  mul1 CFSG.KC.BM.SB3.wf_X2 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_XT2 69)
theorem e_c_TX3 : stripMat CFSG.KC.BM.SB3.T * stripMat CFSG.KC.BM.SB3.X3 = stripMat CFSG.KC.BM.SB3.TX3 :=
  mul1 CFSG.KC.BM.SB3.wf_T CFSG.KC.BM.SB3.wf_X3 (by bm_strips4 CFSG.KC.BM.SB3.c_TX3 69)
theorem e_c_XT3 : stripMat CFSG.KC.BM.SB3.X3 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.TX3 :=
  mul1 CFSG.KC.BM.SB3.wf_X3 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_XT3 69)
theorem e_c_TX4 : stripMat CFSG.KC.BM.SB3.T * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.TX4 :=
  mul1 CFSG.KC.BM.SB3.wf_T CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_TX4 69)
theorem e_c_XT4 : stripMat CFSG.KC.BM.SB3.X4 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.TX4 :=
  mul1 CFSG.KC.BM.SB3.wf_X4 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_XT4 69)
theorem e_c_TX5 : stripMat CFSG.KC.BM.SB3.T * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.TX5 :=
  mul1 CFSG.KC.BM.SB3.wf_T CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_TX5 69)
theorem e_c_XT5 : stripMat CFSG.KC.BM.SB3.X5 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.TX5 :=
  mul1 CFSG.KC.BM.SB3.wf_X5 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_XT5 69)
theorem e_c_TX6 : stripMat CFSG.KC.BM.SB3.T * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.TX6 :=
  mul1 CFSG.KC.BM.SB3.wf_T CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_TX6 69)
theorem e_c_XT6 : stripMat CFSG.KC.BM.SB3.X6 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.TX6 :=
  mul1 CFSG.KC.BM.SB3.wf_X6 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_XT6 69)
theorem e_c_TX7 : stripMat CFSG.KC.BM.SB3.T * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.TX7 :=
  mul1 CFSG.KC.BM.SB3.wf_T CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_TX7 69)
theorem e_c_XT7 : stripMat CFSG.KC.BM.SB3.X7 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.TX7 :=
  mul1 CFSG.KC.BM.SB3.wf_X7 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_XT7 69)
theorem e_c_P01 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.X1 = stripMat CFSG.KC.BM.SB3.P01 :=
  mul1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_X1 (by bm_strips4 CFSG.KC.BM.SB3.c_P01 69)
theorem e_c_Q01 : stripMat CFSG.KC.BM.SB3.X1 * stripMat CFSG.KC.BM.SB3.X0 = stripMat CFSG.KC.BM.SB3.P01 :=
  mul1 CFSG.KC.BM.SB3.wf_X1 CFSG.KC.BM.SB3.wf_X0 (by bm_strips4 CFSG.KC.BM.SB3.c_Q01 69)
theorem e_c_P02 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.P02 :=
  mul1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_P02 69)
theorem e_c_Q02 : stripMat CFSG.KC.BM.SB3.X2 * stripMat CFSG.KC.BM.SB3.X0 = stripMat CFSG.KC.BM.SB3.P02 :=
  mul1 CFSG.KC.BM.SB3.wf_X2 CFSG.KC.BM.SB3.wf_X0 (by bm_strips4 CFSG.KC.BM.SB3.c_Q02 69)
theorem e_c_P03 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.X3 = stripMat CFSG.KC.BM.SB3.P03 :=
  mul1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_X3 (by bm_strips4 CFSG.KC.BM.SB3.c_P03 69)
theorem e_c_Q03 : stripMat CFSG.KC.BM.SB3.X3 * stripMat CFSG.KC.BM.SB3.X0 = stripMat CFSG.KC.BM.SB3.P03 :=
  mul1 CFSG.KC.BM.SB3.wf_X3 CFSG.KC.BM.SB3.wf_X0 (by bm_strips4 CFSG.KC.BM.SB3.c_Q03 69)
theorem e_c_P04 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.P04 :=
  mul1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_P04 69)
theorem e_c_Q04 : stripMat CFSG.KC.BM.SB3.X4 * stripMat CFSG.KC.BM.SB3.X0 = stripMat CFSG.KC.BM.SB3.Q04 :=
  mul1 CFSG.KC.BM.SB3.wf_X4 CFSG.KC.BM.SB3.wf_X0 (by bm_strips4 CFSG.KC.BM.SB3.c_Q04 69)
theorem e_c_QT04 : stripMat CFSG.KC.BM.SB3.Q04 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.P04 :=
  mul1 CFSG.KC.BM.SB3.wf_Q04 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_QT04 69)
theorem e_c_P05 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.P05 :=
  mul1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_P05 69)
theorem e_c_Q05 : stripMat CFSG.KC.BM.SB3.X5 * stripMat CFSG.KC.BM.SB3.X0 = stripMat CFSG.KC.BM.SB3.P05 :=
  mul1 CFSG.KC.BM.SB3.wf_X5 CFSG.KC.BM.SB3.wf_X0 (by bm_strips4 CFSG.KC.BM.SB3.c_Q05 69)
theorem e_c_P06 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.P06 :=
  mul1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_P06 69)
theorem e_c_Q06 : stripMat CFSG.KC.BM.SB3.X6 * stripMat CFSG.KC.BM.SB3.X0 = stripMat CFSG.KC.BM.SB3.P06 :=
  mul1 CFSG.KC.BM.SB3.wf_X6 CFSG.KC.BM.SB3.wf_X0 (by bm_strips4 CFSG.KC.BM.SB3.c_Q06 69)
theorem e_c_P07 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.P07 :=
  mul1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_P07 69)
theorem e_c_Q07 : stripMat CFSG.KC.BM.SB3.X7 * stripMat CFSG.KC.BM.SB3.X0 = stripMat CFSG.KC.BM.SB3.P07 :=
  mul1 CFSG.KC.BM.SB3.wf_X7 CFSG.KC.BM.SB3.wf_X0 (by bm_strips4 CFSG.KC.BM.SB3.c_Q07 69)
theorem e_c_P12 : stripMat CFSG.KC.BM.SB3.X1 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.P12 :=
  mul1 CFSG.KC.BM.SB3.wf_X1 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_P12 69)
theorem e_c_Q12 : stripMat CFSG.KC.BM.SB3.X2 * stripMat CFSG.KC.BM.SB3.X1 = stripMat CFSG.KC.BM.SB3.P12 :=
  mul1 CFSG.KC.BM.SB3.wf_X2 CFSG.KC.BM.SB3.wf_X1 (by bm_strips4 CFSG.KC.BM.SB3.c_Q12 69)
theorem e_c_P13 : stripMat CFSG.KC.BM.SB3.X1 * stripMat CFSG.KC.BM.SB3.X3 = stripMat CFSG.KC.BM.SB3.P13 :=
  mul1 CFSG.KC.BM.SB3.wf_X1 CFSG.KC.BM.SB3.wf_X3 (by bm_strips4 CFSG.KC.BM.SB3.c_P13 69)
theorem e_c_Q13 : stripMat CFSG.KC.BM.SB3.X3 * stripMat CFSG.KC.BM.SB3.X1 = stripMat CFSG.KC.BM.SB3.P13 :=
  mul1 CFSG.KC.BM.SB3.wf_X3 CFSG.KC.BM.SB3.wf_X1 (by bm_strips4 CFSG.KC.BM.SB3.c_Q13 69)
theorem e_c_P14 : stripMat CFSG.KC.BM.SB3.X1 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.P14 :=
  mul1 CFSG.KC.BM.SB3.wf_X1 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_P14 69)
theorem e_c_Q14 : stripMat CFSG.KC.BM.SB3.X4 * stripMat CFSG.KC.BM.SB3.X1 = stripMat CFSG.KC.BM.SB3.P14 :=
  mul1 CFSG.KC.BM.SB3.wf_X4 CFSG.KC.BM.SB3.wf_X1 (by bm_strips4 CFSG.KC.BM.SB3.c_Q14 69)
theorem e_c_P15 : stripMat CFSG.KC.BM.SB3.X1 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.P15 :=
  mul1 CFSG.KC.BM.SB3.wf_X1 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_P15 69)
theorem e_c_Q15 : stripMat CFSG.KC.BM.SB3.X5 * stripMat CFSG.KC.BM.SB3.X1 = stripMat CFSG.KC.BM.SB3.Q15 :=
  mul1 CFSG.KC.BM.SB3.wf_X5 CFSG.KC.BM.SB3.wf_X1 (by bm_strips4 CFSG.KC.BM.SB3.c_Q15 69)
theorem e_c_QT15 : stripMat CFSG.KC.BM.SB3.Q15 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.P15 :=
  mul1 CFSG.KC.BM.SB3.wf_Q15 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_QT15 69)
theorem e_c_P16 : stripMat CFSG.KC.BM.SB3.X1 * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.P16 :=
  mul1 CFSG.KC.BM.SB3.wf_X1 CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_P16 69)
theorem e_c_Q16 : stripMat CFSG.KC.BM.SB3.X6 * stripMat CFSG.KC.BM.SB3.X1 = stripMat CFSG.KC.BM.SB3.P16 :=
  mul1 CFSG.KC.BM.SB3.wf_X6 CFSG.KC.BM.SB3.wf_X1 (by bm_strips4 CFSG.KC.BM.SB3.c_Q16 69)
theorem e_c_P17 : stripMat CFSG.KC.BM.SB3.X1 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.P17 :=
  mul1 CFSG.KC.BM.SB3.wf_X1 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_P17 69)
theorem e_c_Q17 : stripMat CFSG.KC.BM.SB3.X7 * stripMat CFSG.KC.BM.SB3.X1 = stripMat CFSG.KC.BM.SB3.P17 :=
  mul1 CFSG.KC.BM.SB3.wf_X7 CFSG.KC.BM.SB3.wf_X1 (by bm_strips4 CFSG.KC.BM.SB3.c_Q17 69)
theorem e_c_P23 : stripMat CFSG.KC.BM.SB3.X2 * stripMat CFSG.KC.BM.SB3.X3 = stripMat CFSG.KC.BM.SB3.P23 :=
  mul1 CFSG.KC.BM.SB3.wf_X2 CFSG.KC.BM.SB3.wf_X3 (by bm_strips4 CFSG.KC.BM.SB3.c_P23 69)
theorem e_c_Q23 : stripMat CFSG.KC.BM.SB3.X3 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.P23 :=
  mul1 CFSG.KC.BM.SB3.wf_X3 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_Q23 69)
theorem e_c_P24 : stripMat CFSG.KC.BM.SB3.X2 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.P24 :=
  mul1 CFSG.KC.BM.SB3.wf_X2 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_P24 69)
theorem e_c_Q24 : stripMat CFSG.KC.BM.SB3.X4 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.P24 :=
  mul1 CFSG.KC.BM.SB3.wf_X4 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_Q24 69)
theorem e_c_P25 : stripMat CFSG.KC.BM.SB3.X2 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.P25 :=
  mul1 CFSG.KC.BM.SB3.wf_X2 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_P25 69)
theorem e_c_Q25 : stripMat CFSG.KC.BM.SB3.X5 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.P25 :=
  mul1 CFSG.KC.BM.SB3.wf_X5 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_Q25 69)
theorem e_c_P26 : stripMat CFSG.KC.BM.SB3.X2 * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.P26 :=
  mul1 CFSG.KC.BM.SB3.wf_X2 CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_P26 69)
theorem e_c_Q26 : stripMat CFSG.KC.BM.SB3.X6 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.Q26 :=
  mul1 CFSG.KC.BM.SB3.wf_X6 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_Q26 69)
theorem e_c_QT26 : stripMat CFSG.KC.BM.SB3.Q26 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.P26 :=
  mul1 CFSG.KC.BM.SB3.wf_Q26 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_QT26 69)
theorem e_c_P27 : stripMat CFSG.KC.BM.SB3.X2 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.P27 :=
  mul1 CFSG.KC.BM.SB3.wf_X2 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_P27 69)
theorem e_c_Q27 : stripMat CFSG.KC.BM.SB3.X7 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.P27 :=
  mul1 CFSG.KC.BM.SB3.wf_X7 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_Q27 69)
theorem e_c_P34 : stripMat CFSG.KC.BM.SB3.X3 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.P34 :=
  mul1 CFSG.KC.BM.SB3.wf_X3 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_P34 69)
theorem e_c_Q34 : stripMat CFSG.KC.BM.SB3.X4 * stripMat CFSG.KC.BM.SB3.X3 = stripMat CFSG.KC.BM.SB3.P34 :=
  mul1 CFSG.KC.BM.SB3.wf_X4 CFSG.KC.BM.SB3.wf_X3 (by bm_strips4 CFSG.KC.BM.SB3.c_Q34 69)
theorem e_c_P35 : stripMat CFSG.KC.BM.SB3.X3 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.P35 :=
  mul1 CFSG.KC.BM.SB3.wf_X3 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_P35 69)
theorem e_c_Q35 : stripMat CFSG.KC.BM.SB3.X5 * stripMat CFSG.KC.BM.SB3.X3 = stripMat CFSG.KC.BM.SB3.P35 :=
  mul1 CFSG.KC.BM.SB3.wf_X5 CFSG.KC.BM.SB3.wf_X3 (by bm_strips4 CFSG.KC.BM.SB3.c_Q35 69)
theorem e_c_P36 : stripMat CFSG.KC.BM.SB3.X3 * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.P36 :=
  mul1 CFSG.KC.BM.SB3.wf_X3 CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_P36 69)
theorem e_c_Q36 : stripMat CFSG.KC.BM.SB3.X6 * stripMat CFSG.KC.BM.SB3.X3 = stripMat CFSG.KC.BM.SB3.P36 :=
  mul1 CFSG.KC.BM.SB3.wf_X6 CFSG.KC.BM.SB3.wf_X3 (by bm_strips4 CFSG.KC.BM.SB3.c_Q36 69)
theorem e_c_P37 : stripMat CFSG.KC.BM.SB3.X3 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.P37 :=
  mul1 CFSG.KC.BM.SB3.wf_X3 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_P37 69)
theorem e_c_Q37 : stripMat CFSG.KC.BM.SB3.X7 * stripMat CFSG.KC.BM.SB3.X3 = stripMat CFSG.KC.BM.SB3.Q37 :=
  mul1 CFSG.KC.BM.SB3.wf_X7 CFSG.KC.BM.SB3.wf_X3 (by bm_strips4 CFSG.KC.BM.SB3.c_Q37 69)
theorem e_c_QT37 : stripMat CFSG.KC.BM.SB3.Q37 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.P37 :=
  mul1 CFSG.KC.BM.SB3.wf_Q37 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_QT37 69)
theorem e_c_P45 : stripMat CFSG.KC.BM.SB3.X4 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.P45 :=
  mul1 CFSG.KC.BM.SB3.wf_X4 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_P45 69)
theorem e_c_Q45 : stripMat CFSG.KC.BM.SB3.X5 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.P45 :=
  mul1 CFSG.KC.BM.SB3.wf_X5 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_Q45 69)
theorem e_c_P46 : stripMat CFSG.KC.BM.SB3.X4 * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.P46 :=
  mul1 CFSG.KC.BM.SB3.wf_X4 CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_P46 69)
theorem e_c_Q46 : stripMat CFSG.KC.BM.SB3.X6 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.P46 :=
  mul1 CFSG.KC.BM.SB3.wf_X6 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_Q46 69)
theorem e_c_P47 : stripMat CFSG.KC.BM.SB3.X4 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.P47 :=
  mul1 CFSG.KC.BM.SB3.wf_X4 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_P47 69)
theorem e_c_Q47 : stripMat CFSG.KC.BM.SB3.X7 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.P47 :=
  mul1 CFSG.KC.BM.SB3.wf_X7 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_Q47 69)
theorem e_c_P56 : stripMat CFSG.KC.BM.SB3.X5 * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.P56 :=
  mul1 CFSG.KC.BM.SB3.wf_X5 CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_P56 69)
theorem e_c_Q56 : stripMat CFSG.KC.BM.SB3.X6 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.P56 :=
  mul1 CFSG.KC.BM.SB3.wf_X6 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_Q56 69)
theorem e_c_P57 : stripMat CFSG.KC.BM.SB3.X5 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.P57 :=
  mul1 CFSG.KC.BM.SB3.wf_X5 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_P57 69)
theorem e_c_Q57 : stripMat CFSG.KC.BM.SB3.X7 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.P57 :=
  mul1 CFSG.KC.BM.SB3.wf_X7 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_Q57 69)
theorem e_c_P67 : stripMat CFSG.KC.BM.SB3.X6 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.P67 :=
  mul1 CFSG.KC.BM.SB3.wf_X6 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_P67 69)
theorem e_c_Q67 : stripMat CFSG.KC.BM.SB3.X7 * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.P67 :=
  mul1 CFSG.KC.BM.SB3.wf_X7 CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_Q67 69)
theorem e_c_MT0 : stripMat CFSG.KC.BM.SB3.M0 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.MT0 :=
  mul1 CFSG.KC.BM.SB3.wf_M0 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_MT0 69)
theorem e_c_TM0 : stripMat CFSG.KC.BM.SB3.T * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.MT0 :=
  mul1 CFSG.KC.BM.SB3.wf_T CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_TM0 69)
theorem e_c_MT1 : stripMat CFSG.KC.BM.SB3.M1 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.MT1 :=
  mul1 CFSG.KC.BM.SB3.wf_M1 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_MT1 69)
theorem e_c_TM1 : stripMat CFSG.KC.BM.SB3.T * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.MT1 :=
  mul1 CFSG.KC.BM.SB3.wf_T CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_TM1 69)
theorem e_c_Ac0_0_1 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.Ac0_0_1 :=
  mul1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_0_1 69)
theorem e_c_Ac0_0_2 : stripMat CFSG.KC.BM.SB3.Ac0_0_1 * stripMat CFSG.KC.BM.SB3.Xs4 = stripMat CFSG.KC.BM.SB3.Ac0_0_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_0_1 CFSG.KC.BM.SB3.wf_Xs4 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_0_2 69)
theorem e_c_L0_0 : stripMat CFSG.KC.BM.SB3.M0 * stripMat CFSG.KC.BM.SB3.X0 = stripMat CFSG.KC.BM.SB3.L0_0 :=
  mul1 CFSG.KC.BM.SB3.wf_M0 CFSG.KC.BM.SB3.wf_X0 (by bm_strips4 CFSG.KC.BM.SB3.c_L0_0 69)
theorem e_c_R0_0 : stripMat CFSG.KC.BM.SB3.Ac0_0_2 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.L0_0 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_0_2 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_R0_0 69)
theorem e_c_Ac0_1_1 : stripMat CFSG.KC.BM.SB3.Xs1 * stripMat CFSG.KC.BM.SB3.X3 = stripMat CFSG.KC.BM.SB3.Ac0_1_1 :=
  mul1 CFSG.KC.BM.SB3.wf_Xs1 CFSG.KC.BM.SB3.wf_X3 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_1_1 69)
theorem e_c_Ac0_1_2 : stripMat CFSG.KC.BM.SB3.Ac0_1_1 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.Ac0_1_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_1_1 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_1_2 69)
theorem e_c_L0_1 : stripMat CFSG.KC.BM.SB3.M0 * stripMat CFSG.KC.BM.SB3.X1 = stripMat CFSG.KC.BM.SB3.L0_1 :=
  mul1 CFSG.KC.BM.SB3.wf_M0 CFSG.KC.BM.SB3.wf_X1 (by bm_strips4 CFSG.KC.BM.SB3.c_L0_1 69)
theorem e_c_R0_1 : stripMat CFSG.KC.BM.SB3.Ac0_1_2 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.L0_1 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_1_2 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_R0_1 69)
theorem e_c_Ac0_2_1 : stripMat CFSG.KC.BM.SB3.Xs1 * stripMat CFSG.KC.BM.SB3.Xs3 = stripMat CFSG.KC.BM.SB3.Ac0_2_1 :=
  mul1 CFSG.KC.BM.SB3.wf_Xs1 CFSG.KC.BM.SB3.wf_Xs3 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_2_1 69)
theorem e_c_Ac0_2_2 : stripMat CFSG.KC.BM.SB3.Ac0_2_1 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.Ac0_2_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_2_1 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_2_2 69)
theorem e_c_Ac0_2_3 : stripMat CFSG.KC.BM.SB3.Ac0_2_2 * stripMat CFSG.KC.BM.SB3.T2 = stripMat CFSG.KC.BM.SB3.Ac0_2_3 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_2_2 CFSG.KC.BM.SB3.wf_T2 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_2_3 69)
theorem e_c_L0_2 : stripMat CFSG.KC.BM.SB3.M0 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.L0_2 :=
  mul1 CFSG.KC.BM.SB3.wf_M0 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_L0_2 69)
theorem e_c_R0_2 : stripMat CFSG.KC.BM.SB3.Ac0_2_3 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.L0_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_2_3 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_R0_2 69)
theorem e_c_Ac0_3_1 : stripMat CFSG.KC.BM.SB3.Xs0 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.Ac0_3_1 :=
  mul1 CFSG.KC.BM.SB3.wf_Xs0 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_3_1 69)
theorem e_c_Ac0_3_2 : stripMat CFSG.KC.BM.SB3.Ac0_3_1 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.Ac0_3_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_3_1 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_3_2 69)
theorem e_c_Ac0_3_3 : stripMat CFSG.KC.BM.SB3.Ac0_3_2 * stripMat CFSG.KC.BM.SB3.T2 = stripMat CFSG.KC.BM.SB3.Ac0_3_3 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_3_2 CFSG.KC.BM.SB3.wf_T2 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_3_3 69)
theorem e_c_L0_3 : stripMat CFSG.KC.BM.SB3.M0 * stripMat CFSG.KC.BM.SB3.X3 = stripMat CFSG.KC.BM.SB3.L0_3 :=
  mul1 CFSG.KC.BM.SB3.wf_M0 CFSG.KC.BM.SB3.wf_X3 (by bm_strips4 CFSG.KC.BM.SB3.c_L0_3 69)
theorem e_c_R0_3 : stripMat CFSG.KC.BM.SB3.Ac0_3_3 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.L0_3 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_3_3 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_R0_3 69)
theorem e_c_Ac0_4_1 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.Ac0_4_1 :=
  mul1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_4_1 69)
theorem e_c_Ac0_4_2 : stripMat CFSG.KC.BM.SB3.Ac0_4_1 * stripMat CFSG.KC.BM.SB3.Xs6 = stripMat CFSG.KC.BM.SB3.Ac0_4_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_4_1 CFSG.KC.BM.SB3.wf_Xs6 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_4_2 69)
theorem e_c_Ac0_4_3 : stripMat CFSG.KC.BM.SB3.Ac0_4_2 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.Ac0_4_3 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_4_2 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_4_3 69)
theorem e_c_L0_4 : stripMat CFSG.KC.BM.SB3.M0 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.L0_4 :=
  mul1 CFSG.KC.BM.SB3.wf_M0 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_L0_4 69)
theorem e_c_R0_4 : stripMat CFSG.KC.BM.SB3.Ac0_4_3 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.L0_4 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_4_3 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_R0_4 69)
theorem e_c_Ac0_5_1 : stripMat CFSG.KC.BM.SB3.Xs1 * stripMat CFSG.KC.BM.SB3.Xs5 = stripMat CFSG.KC.BM.SB3.Ac0_5_1 :=
  mul1 CFSG.KC.BM.SB3.wf_Xs1 CFSG.KC.BM.SB3.wf_Xs5 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_5_1 69)
theorem e_c_Ac0_5_2 : stripMat CFSG.KC.BM.SB3.Ac0_5_1 * stripMat CFSG.KC.BM.SB3.Xs7 = stripMat CFSG.KC.BM.SB3.Ac0_5_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_5_1 CFSG.KC.BM.SB3.wf_Xs7 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_5_2 69)
theorem e_c_L0_5 : stripMat CFSG.KC.BM.SB3.M0 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.L0_5 :=
  mul1 CFSG.KC.BM.SB3.wf_M0 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_L0_5 69)
theorem e_c_R0_5 : stripMat CFSG.KC.BM.SB3.Ac0_5_2 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.L0_5 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_5_2 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_R0_5 69)
theorem e_c_Ac0_6_1 : stripMat CFSG.KC.BM.SB3.Xs1 * stripMat CFSG.KC.BM.SB3.Xs5 = stripMat CFSG.KC.BM.SB3.Ac0_6_1 :=
  mul1 CFSG.KC.BM.SB3.wf_Xs1 CFSG.KC.BM.SB3.wf_Xs5 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_6_1 69)
theorem e_c_Ac0_6_2 : stripMat CFSG.KC.BM.SB3.Ac0_6_1 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.Ac0_6_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_6_1 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_6_2 69)
theorem e_c_Ac0_6_3 : stripMat CFSG.KC.BM.SB3.Ac0_6_2 * stripMat CFSG.KC.BM.SB3.T2 = stripMat CFSG.KC.BM.SB3.Ac0_6_3 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_6_2 CFSG.KC.BM.SB3.wf_T2 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_6_3 69)
theorem e_c_L0_6 : stripMat CFSG.KC.BM.SB3.M0 * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.L0_6 :=
  mul1 CFSG.KC.BM.SB3.wf_M0 CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_L0_6 69)
theorem e_c_R0_6 : stripMat CFSG.KC.BM.SB3.Ac0_6_3 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.L0_6 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_6_3 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_R0_6 69)
theorem e_c_Ac0_7_1 : stripMat CFSG.KC.BM.SB3.Xs0 * stripMat CFSG.KC.BM.SB3.Xs4 = stripMat CFSG.KC.BM.SB3.Ac0_7_1 :=
  mul1 CFSG.KC.BM.SB3.wf_Xs0 CFSG.KC.BM.SB3.wf_Xs4 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_7_1 69)
theorem e_c_Ac0_7_2 : stripMat CFSG.KC.BM.SB3.Ac0_7_1 * stripMat CFSG.KC.BM.SB3.Xs6 = stripMat CFSG.KC.BM.SB3.Ac0_7_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_7_1 CFSG.KC.BM.SB3.wf_Xs6 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac0_7_2 69)
theorem e_c_L0_7 : stripMat CFSG.KC.BM.SB3.M0 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.L0_7 :=
  mul1 CFSG.KC.BM.SB3.wf_M0 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_L0_7 69)
theorem e_c_R0_7 : stripMat CFSG.KC.BM.SB3.Ac0_7_2 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.L0_7 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac0_7_2 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_R0_7 69)
theorem e_c_Ac1_0_1 : stripMat CFSG.KC.BM.SB3.Xs2 * stripMat CFSG.KC.BM.SB3.Xs3 = stripMat CFSG.KC.BM.SB3.Ac1_0_1 :=
  mul1 CFSG.KC.BM.SB3.wf_Xs2 CFSG.KC.BM.SB3.wf_Xs3 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_0_1 69)
theorem e_c_Ac1_0_2 : stripMat CFSG.KC.BM.SB3.Ac1_0_1 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.Ac1_0_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_0_1 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_0_2 69)
theorem e_c_Ac1_0_3 : stripMat CFSG.KC.BM.SB3.Ac1_0_2 * stripMat CFSG.KC.BM.SB3.Xs5 = stripMat CFSG.KC.BM.SB3.Ac1_0_3 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_0_2 CFSG.KC.BM.SB3.wf_Xs5 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_0_3 69)
theorem e_c_Ac1_0_4 : stripMat CFSG.KC.BM.SB3.Ac1_0_3 * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.Ac1_0_4 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_0_3 CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_0_4 69)
theorem e_c_Ac1_0_5 : stripMat CFSG.KC.BM.SB3.Ac1_0_4 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.Ac1_0_5 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_0_4 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_0_5 69)
theorem e_c_Ac1_0_6 : stripMat CFSG.KC.BM.SB3.Ac1_0_5 * stripMat CFSG.KC.BM.SB3.T2 = stripMat CFSG.KC.BM.SB3.Ac1_0_6 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_0_5 CFSG.KC.BM.SB3.wf_T2 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_0_6 69)
theorem e_c_L1_0 : stripMat CFSG.KC.BM.SB3.M1 * stripMat CFSG.KC.BM.SB3.X0 = stripMat CFSG.KC.BM.SB3.L1_0 :=
  mul1 CFSG.KC.BM.SB3.wf_M1 CFSG.KC.BM.SB3.wf_X0 (by bm_strips4 CFSG.KC.BM.SB3.c_L1_0 69)
theorem e_c_R1_0 : stripMat CFSG.KC.BM.SB3.Ac1_0_6 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.L1_0 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_0_6 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_R1_0 69)
theorem e_c_Ac1_1_1 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.Xs1 = stripMat CFSG.KC.BM.SB3.Ac1_1_1 :=
  mul1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_Xs1 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_1_1 69)
theorem e_c_Ac1_1_2 : stripMat CFSG.KC.BM.SB3.Ac1_1_1 * stripMat CFSG.KC.BM.SB3.Xs2 = stripMat CFSG.KC.BM.SB3.Ac1_1_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_1_1 CFSG.KC.BM.SB3.wf_Xs2 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_1_2 69)
theorem e_c_Ac1_1_3 : stripMat CFSG.KC.BM.SB3.Ac1_1_2 * stripMat CFSG.KC.BM.SB3.Xs3 = stripMat CFSG.KC.BM.SB3.Ac1_1_3 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_1_2 CFSG.KC.BM.SB3.wf_Xs3 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_1_3 69)
theorem e_c_Ac1_1_4 : stripMat CFSG.KC.BM.SB3.Ac1_1_3 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.Ac1_1_4 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_1_3 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_1_4 69)
theorem e_c_Ac1_1_5 : stripMat CFSG.KC.BM.SB3.Ac1_1_4 * stripMat CFSG.KC.BM.SB3.Xs5 = stripMat CFSG.KC.BM.SB3.Ac1_1_5 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_1_4 CFSG.KC.BM.SB3.wf_Xs5 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_1_5 69)
theorem e_c_L1_1 : stripMat CFSG.KC.BM.SB3.M1 * stripMat CFSG.KC.BM.SB3.X1 = stripMat CFSG.KC.BM.SB3.L1_1 :=
  mul1 CFSG.KC.BM.SB3.wf_M1 CFSG.KC.BM.SB3.wf_X1 (by bm_strips4 CFSG.KC.BM.SB3.c_L1_1 69)
theorem e_c_R1_1 : stripMat CFSG.KC.BM.SB3.Ac1_1_5 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.L1_1 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_1_5 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_R1_1 69)
theorem e_c_Ac1_2_1 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.X1 = stripMat CFSG.KC.BM.SB3.Ac1_2_1 :=
  mul1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_X1 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_2_1 69)
theorem e_c_Ac1_2_2 : stripMat CFSG.KC.BM.SB3.Ac1_2_1 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.Ac1_2_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_2_1 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_2_2 69)
theorem e_c_Ac1_2_3 : stripMat CFSG.KC.BM.SB3.Ac1_2_2 * stripMat CFSG.KC.BM.SB3.Xs3 = stripMat CFSG.KC.BM.SB3.Ac1_2_3 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_2_2 CFSG.KC.BM.SB3.wf_Xs3 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_2_3 69)
theorem e_c_Ac1_2_4 : stripMat CFSG.KC.BM.SB3.Ac1_2_3 * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.Ac1_2_4 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_2_3 CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_2_4 69)
theorem e_c_Ac1_2_5 : stripMat CFSG.KC.BM.SB3.Ac1_2_4 * stripMat CFSG.KC.BM.SB3.Xs7 = stripMat CFSG.KC.BM.SB3.Ac1_2_5 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_2_4 CFSG.KC.BM.SB3.wf_Xs7 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_2_5 69)
theorem e_c_Ac1_2_6 : stripMat CFSG.KC.BM.SB3.Ac1_2_5 * stripMat CFSG.KC.BM.SB3.T2 = stripMat CFSG.KC.BM.SB3.Ac1_2_6 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_2_5 CFSG.KC.BM.SB3.wf_T2 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_2_6 69)
theorem e_c_L1_2 : stripMat CFSG.KC.BM.SB3.M1 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.L1_2 :=
  mul1 CFSG.KC.BM.SB3.wf_M1 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_L1_2 69)
theorem e_c_R1_2 : stripMat CFSG.KC.BM.SB3.Ac1_2_6 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.L1_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_2_6 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_R1_2 69)
theorem e_c_Ac1_3_1 : stripMat CFSG.KC.BM.SB3.Xs0 * stripMat CFSG.KC.BM.SB3.Xs1 = stripMat CFSG.KC.BM.SB3.Ac1_3_1 :=
  mul1 CFSG.KC.BM.SB3.wf_Xs0 CFSG.KC.BM.SB3.wf_Xs1 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_3_1 69)
theorem e_c_Ac1_3_2 : stripMat CFSG.KC.BM.SB3.Ac1_3_1 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.Ac1_3_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_3_1 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_3_2 69)
theorem e_c_Ac1_3_3 : stripMat CFSG.KC.BM.SB3.Ac1_3_2 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.Ac1_3_3 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_3_2 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_3_3 69)
theorem e_c_Ac1_3_4 : stripMat CFSG.KC.BM.SB3.Ac1_3_3 * stripMat CFSG.KC.BM.SB3.Xs6 = stripMat CFSG.KC.BM.SB3.Ac1_3_4 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_3_3 CFSG.KC.BM.SB3.wf_Xs6 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_3_4 69)
theorem e_c_Ac1_3_5 : stripMat CFSG.KC.BM.SB3.Ac1_3_4 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.Ac1_3_5 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_3_4 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_3_5 69)
theorem e_c_L1_3 : stripMat CFSG.KC.BM.SB3.M1 * stripMat CFSG.KC.BM.SB3.X3 = stripMat CFSG.KC.BM.SB3.L1_3 :=
  mul1 CFSG.KC.BM.SB3.wf_M1 CFSG.KC.BM.SB3.wf_X3 (by bm_strips4 CFSG.KC.BM.SB3.c_L1_3 69)
theorem e_c_R1_3 : stripMat CFSG.KC.BM.SB3.Ac1_3_5 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.L1_3 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_3_5 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_R1_3 69)
theorem e_c_Ac1_4_1 : stripMat CFSG.KC.BM.SB3.Xs0 * stripMat CFSG.KC.BM.SB3.X1 = stripMat CFSG.KC.BM.SB3.Ac1_4_1 :=
  mul1 CFSG.KC.BM.SB3.wf_Xs0 CFSG.KC.BM.SB3.wf_X1 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_4_1 69)
theorem e_c_Ac1_4_2 : stripMat CFSG.KC.BM.SB3.Ac1_4_1 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.Ac1_4_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_4_1 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_4_2 69)
theorem e_c_Ac1_4_3 : stripMat CFSG.KC.BM.SB3.Ac1_4_2 * stripMat CFSG.KC.BM.SB3.X3 = stripMat CFSG.KC.BM.SB3.Ac1_4_3 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_4_2 CFSG.KC.BM.SB3.wf_X3 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_4_3 69)
theorem e_c_Ac1_4_4 : stripMat CFSG.KC.BM.SB3.Ac1_4_3 * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.Ac1_4_4 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_4_3 CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_4_4 69)
theorem e_c_Ac1_4_5 : stripMat CFSG.KC.BM.SB3.Ac1_4_4 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.Ac1_4_5 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_4_4 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_4_5 69)
theorem e_c_Ac1_4_6 : stripMat CFSG.KC.BM.SB3.Ac1_4_5 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.Ac1_4_6 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_4_5 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_4_6 69)
theorem e_c_L1_4 : stripMat CFSG.KC.BM.SB3.M1 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.L1_4 :=
  mul1 CFSG.KC.BM.SB3.wf_M1 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_L1_4 69)
theorem e_c_R1_4 : stripMat CFSG.KC.BM.SB3.Ac1_4_6 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.L1_4 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_4_6 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_R1_4 69)
theorem e_c_Ac1_5_1 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.Xs1 = stripMat CFSG.KC.BM.SB3.Ac1_5_1 :=
  mul1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_Xs1 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_5_1 69)
theorem e_c_Ac1_5_2 : stripMat CFSG.KC.BM.SB3.Ac1_5_1 * stripMat CFSG.KC.BM.SB3.Xs4 = stripMat CFSG.KC.BM.SB3.Ac1_5_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_5_1 CFSG.KC.BM.SB3.wf_Xs4 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_5_2 69)
theorem e_c_Ac1_5_3 : stripMat CFSG.KC.BM.SB3.Ac1_5_2 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.Ac1_5_3 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_5_2 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_5_3 69)
theorem e_c_Ac1_5_4 : stripMat CFSG.KC.BM.SB3.Ac1_5_3 * stripMat CFSG.KC.BM.SB3.Xs6 = stripMat CFSG.KC.BM.SB3.Ac1_5_4 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_5_3 CFSG.KC.BM.SB3.wf_Xs6 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_5_4 69)
theorem e_c_Ac1_5_5 : stripMat CFSG.KC.BM.SB3.Ac1_5_4 * stripMat CFSG.KC.BM.SB3.Xs7 = stripMat CFSG.KC.BM.SB3.Ac1_5_5 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_5_4 CFSG.KC.BM.SB3.wf_Xs7 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_5_5 69)
theorem e_c_L1_5 : stripMat CFSG.KC.BM.SB3.M1 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.L1_5 :=
  mul1 CFSG.KC.BM.SB3.wf_M1 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_L1_5 69)
theorem e_c_R1_5 : stripMat CFSG.KC.BM.SB3.Ac1_5_5 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.L1_5 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_5_5 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_R1_5 69)
theorem e_c_Ac1_6_1 : stripMat CFSG.KC.BM.SB3.X2 * stripMat CFSG.KC.BM.SB3.Xs3 = stripMat CFSG.KC.BM.SB3.Ac1_6_1 :=
  mul1 CFSG.KC.BM.SB3.wf_X2 CFSG.KC.BM.SB3.wf_Xs3 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_6_1 69)
theorem e_c_Ac1_6_2 : stripMat CFSG.KC.BM.SB3.Ac1_6_1 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.Ac1_6_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_6_1 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_6_2 69)
theorem e_c_Ac1_6_3 : stripMat CFSG.KC.BM.SB3.Ac1_6_2 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.Ac1_6_3 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_6_2 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_6_3 69)
theorem e_c_Ac1_6_4 : stripMat CFSG.KC.BM.SB3.Ac1_6_3 * stripMat CFSG.KC.BM.SB3.Xs6 = stripMat CFSG.KC.BM.SB3.Ac1_6_4 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_6_3 CFSG.KC.BM.SB3.wf_Xs6 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_6_4 69)
theorem e_c_Ac1_6_5 : stripMat CFSG.KC.BM.SB3.Ac1_6_4 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.Ac1_6_5 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_6_4 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_6_5 69)
theorem e_c_Ac1_6_6 : stripMat CFSG.KC.BM.SB3.Ac1_6_5 * stripMat CFSG.KC.BM.SB3.T2 = stripMat CFSG.KC.BM.SB3.Ac1_6_6 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_6_5 CFSG.KC.BM.SB3.wf_T2 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_6_6 69)
theorem e_c_L1_6 : stripMat CFSG.KC.BM.SB3.M1 * stripMat CFSG.KC.BM.SB3.X6 = stripMat CFSG.KC.BM.SB3.L1_6 :=
  mul1 CFSG.KC.BM.SB3.wf_M1 CFSG.KC.BM.SB3.wf_X6 (by bm_strips4 CFSG.KC.BM.SB3.c_L1_6 69)
theorem e_c_R1_6 : stripMat CFSG.KC.BM.SB3.Ac1_6_6 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.L1_6 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_6_6 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_R1_6 69)
theorem e_c_Ac1_7_1 : stripMat CFSG.KC.BM.SB3.X0 * stripMat CFSG.KC.BM.SB3.X1 = stripMat CFSG.KC.BM.SB3.Ac1_7_1 :=
  mul1 CFSG.KC.BM.SB3.wf_X0 CFSG.KC.BM.SB3.wf_X1 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_7_1 69)
theorem e_c_Ac1_7_2 : stripMat CFSG.KC.BM.SB3.Ac1_7_1 * stripMat CFSG.KC.BM.SB3.X2 = stripMat CFSG.KC.BM.SB3.Ac1_7_2 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_7_1 CFSG.KC.BM.SB3.wf_X2 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_7_2 69)
theorem e_c_Ac1_7_3 : stripMat CFSG.KC.BM.SB3.Ac1_7_2 * stripMat CFSG.KC.BM.SB3.Xs3 = stripMat CFSG.KC.BM.SB3.Ac1_7_3 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_7_2 CFSG.KC.BM.SB3.wf_Xs3 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_7_3 69)
theorem e_c_Ac1_7_4 : stripMat CFSG.KC.BM.SB3.Ac1_7_3 * stripMat CFSG.KC.BM.SB3.X4 = stripMat CFSG.KC.BM.SB3.Ac1_7_4 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_7_3 CFSG.KC.BM.SB3.wf_X4 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_7_4 69)
theorem e_c_Ac1_7_5 : stripMat CFSG.KC.BM.SB3.Ac1_7_4 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.Ac1_7_5 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_7_4 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_Ac1_7_5 69)
theorem e_c_L1_7 : stripMat CFSG.KC.BM.SB3.M1 * stripMat CFSG.KC.BM.SB3.X7 = stripMat CFSG.KC.BM.SB3.L1_7 :=
  mul1 CFSG.KC.BM.SB3.wf_M1 CFSG.KC.BM.SB3.wf_X7 (by bm_strips4 CFSG.KC.BM.SB3.c_L1_7 69)
theorem e_c_R1_7 : stripMat CFSG.KC.BM.SB3.Ac1_7_5 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.L1_7 :=
  mul1 CFSG.KC.BM.SB3.wf_Ac1_7_5 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_R1_7 69)

theorem sqX0 : stripMat CFSG.KC.BM.SB3.X0 ^ 2 = stripMat CFSG.KC.BM.SB3.Xs0 := by rw [sq]; exact e_c_Xs0
theorem sqX1 : stripMat CFSG.KC.BM.SB3.X1 ^ 2 = stripMat CFSG.KC.BM.SB3.Xs1 := by rw [sq]; exact e_c_Xs1
theorem sqX2 : stripMat CFSG.KC.BM.SB3.X2 ^ 2 = stripMat CFSG.KC.BM.SB3.Xs2 := by rw [sq]; exact e_c_Xs2
theorem sqX3 : stripMat CFSG.KC.BM.SB3.X3 ^ 2 = stripMat CFSG.KC.BM.SB3.Xs3 := by rw [sq]; exact e_c_Xs3
theorem sqX4 : stripMat CFSG.KC.BM.SB3.X4 ^ 2 = stripMat CFSG.KC.BM.SB3.Xs4 := by rw [sq]; exact e_c_Xs4
theorem sqX5 : stripMat CFSG.KC.BM.SB3.X5 ^ 2 = stripMat CFSG.KC.BM.SB3.Xs5 := by rw [sq]; exact e_c_Xs5
theorem sqX6 : stripMat CFSG.KC.BM.SB3.X6 ^ 2 = stripMat CFSG.KC.BM.SB3.Xs6 := by rw [sq]; exact e_c_Xs6
theorem sqX7 : stripMat CFSG.KC.BM.SB3.X7 ^ 2 = stripMat CFSG.KC.BM.SB3.Xs7 := by rw [sq]; exact e_c_Xs7
theorem sqT : stripMat CFSG.KC.BM.SB3.T ^ 2 = stripMat CFSG.KC.BM.SB3.T2 := by rw [sq]; exact e_c_T2

open CFSG.Monster.B.Primes.Native in
@[expose] noncomputable def tB : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 225
@[expose] noncomputable def x0B : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 360
@[expose] noncomputable def x1B : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 365
@[expose] noncomputable def x2B : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 367
@[expose] noncomputable def x3B : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 369
@[expose] noncomputable def x4B : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 372
@[expose] noncomputable def x5B : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 375
@[expose] noncomputable def x6B : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 379
@[expose] noncomputable def x7B : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 382
@[expose] noncomputable def m0B : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 340
@[expose] noncomputable def m1B : CFSG.Blueprint.NativeSporadic.B := runG prog bA₁ bA₂ 357

theorem vals : bMat tB = stripMat CFSG.KC.BM.SB3.T ∧ bMat x0B = stripMat CFSG.KC.BM.SB3.X0 ∧ bMat x1B = stripMat CFSG.KC.BM.SB3.X1 ∧ bMat x2B = stripMat CFSG.KC.BM.SB3.X2 ∧ bMat x3B = stripMat CFSG.KC.BM.SB3.X3 ∧ bMat x4B = stripMat CFSG.KC.BM.SB3.X4 ∧ bMat x5B = stripMat CFSG.KC.BM.SB3.X5 ∧ bMat x6B = stripMat CFSG.KC.BM.SB3.X6 ∧ bMat x7B = stripMat CFSG.KC.BM.SB3.X7 ∧ bMat m0B = stripMat CFSG.KC.BM.SB3.M0 ∧ bMat m1B = stripMat CFSG.KC.BM.SB3.M1 := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regs_ok
  exact ⟨hR 0 (by norm_num), hR 1 (by norm_num), hR 2 (by norm_num), hR 3 (by norm_num), hR 4 (by norm_num), hR 5 (by norm_num), hR 6 (by norm_num), hR 7 (by norm_num), hR 8 (by norm_num), hR 9 (by norm_num), hR 10 (by norm_num)⟩

theorem vT : bMat tB = stripMat CFSG.KC.BM.SB3.T := vals.1
theorem vX0 : bMat x0B = stripMat CFSG.KC.BM.SB3.X0 := vals.2.1
theorem vX1 : bMat x1B = stripMat CFSG.KC.BM.SB3.X1 := vals.2.2.1
theorem vX2 : bMat x2B = stripMat CFSG.KC.BM.SB3.X2 := vals.2.2.2.1
theorem vX3 : bMat x3B = stripMat CFSG.KC.BM.SB3.X3 := vals.2.2.2.2.1
theorem vX4 : bMat x4B = stripMat CFSG.KC.BM.SB3.X4 := vals.2.2.2.2.2.1
theorem vX5 : bMat x5B = stripMat CFSG.KC.BM.SB3.X5 := vals.2.2.2.2.2.2.1
theorem vX6 : bMat x6B = stripMat CFSG.KC.BM.SB3.X6 := vals.2.2.2.2.2.2.2.1
theorem vX7 : bMat x7B = stripMat CFSG.KC.BM.SB3.X7 := vals.2.2.2.2.2.2.2.2.1
theorem vM0 : bMat m0B = stripMat CFSG.KC.BM.SB3.M0 := vals.2.2.2.2.2.2.2.2.2.1
theorem vM1 : bMat m1B = stripMat CFSG.KC.BM.SB3.M1 := vals.2.2.2.2.2.2.2.2.2.2

@[expose] noncomputable def xB : Fin 8 → CFSG.Blueprint.NativeSporadic.B := ![x0B, x1B, x2B, x3B, x4B, x5B, x6B, x7B]
@[expose] noncomputable def mB : Fin 2 → CFSG.Blueprint.NativeSporadic.B := ![m0B, m1B]
@[expose] def vB : Fin 2 → V := ![![0, 1, 2, 1, 1, 1, 1, 1], ![0, 2, 0, 2, 1, 0, 2, 2]]

theorem tB3 : tB ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, vT, map_one, pow_succ', sqT]; exact e_c_Tcube
theorem tB1 : tB ≠ 1 := by
  apply ne_one_of_bMat
  rw [vT]; exact ne1 CFSG.KC.BM.SB3.wf_T CFSG.KC.BM.SB3.neT
theorem x3_0 : x0B ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, vX0, map_one, pow_succ', sqX0]; exact e_c_Xcube0
theorem xt_0 : x0B * tB = tB * x0B := by
  apply bMat_injective
  rw [map_mul, map_mul, vX0, vT, e_c_XT0, e_c_TX0]
theorem x3_1 : x1B ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, vX1, map_one, pow_succ', sqX1]; exact e_c_Xcube1
theorem xt_1 : x1B * tB = tB * x1B := by
  apply bMat_injective
  rw [map_mul, map_mul, vX1, vT, e_c_XT1, e_c_TX1]
theorem x3_2 : x2B ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, vX2, map_one, pow_succ', sqX2]; exact e_c_Xcube2
theorem xt_2 : x2B * tB = tB * x2B := by
  apply bMat_injective
  rw [map_mul, map_mul, vX2, vT, e_c_XT2, e_c_TX2]
theorem x3_3 : x3B ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, vX3, map_one, pow_succ', sqX3]; exact e_c_Xcube3
theorem xt_3 : x3B * tB = tB * x3B := by
  apply bMat_injective
  rw [map_mul, map_mul, vX3, vT, e_c_XT3, e_c_TX3]
theorem x3_4 : x4B ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, vX4, map_one, pow_succ', sqX4]; exact e_c_Xcube4
theorem xt_4 : x4B * tB = tB * x4B := by
  apply bMat_injective
  rw [map_mul, map_mul, vX4, vT, e_c_XT4, e_c_TX4]
theorem x3_5 : x5B ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, vX5, map_one, pow_succ', sqX5]; exact e_c_Xcube5
theorem xt_5 : x5B * tB = tB * x5B := by
  apply bMat_injective
  rw [map_mul, map_mul, vX5, vT, e_c_XT5, e_c_TX5]
theorem x3_6 : x6B ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, vX6, map_one, pow_succ', sqX6]; exact e_c_Xcube6
theorem xt_6 : x6B * tB = tB * x6B := by
  apply bMat_injective
  rw [map_mul, map_mul, vX6, vT, e_c_XT6, e_c_TX6]
theorem x3_7 : x7B ^ 3 = 1 := by
  apply bMat_injective
  rw [map_pow, vX7, map_one, pow_succ', sqX7]; exact e_c_Xcube7
theorem xt_7 : x7B * tB = tB * x7B := by
  apply bMat_injective
  rw [map_mul, map_mul, vX7, vT, e_c_XT7, e_c_TX7]
theorem mt_0 : m0B * tB = tB * m0B := by
  apply bMat_injective
  rw [map_mul, map_mul, vM0, vT, e_c_MT0, e_c_TM0]
theorem mt_1 : m1B * tB = tB * m1B := by
  apply bMat_injective
  rw [map_mul, map_mul, vM1, vT, e_c_MT1, e_c_TM1]
theorem xx_0_1 : x0B * x1B = x1B * x0B * tB ^ (frmW 0 1).val := by
  apply bMat_injective
  have hk : (frmW 0 1).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX0, vX1, vT, pow_zero, mul_one, e_c_P01, e_c_Q01]
theorem xx_0_2 : x0B * x2B = x2B * x0B * tB ^ (frmW 0 2).val := by
  apply bMat_injective
  have hk : (frmW 0 2).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX0, vX2, vT, pow_zero, mul_one, e_c_P02, e_c_Q02]
theorem xx_0_3 : x0B * x3B = x3B * x0B * tB ^ (frmW 0 3).val := by
  apply bMat_injective
  have hk : (frmW 0 3).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX0, vX3, vT, pow_zero, mul_one, e_c_P03, e_c_Q03]
theorem xx_0_4 : x0B * x4B = x4B * x0B * tB ^ (frmW 0 4).val := by
  apply bMat_injective
  have hk : (frmW 0 4).val = 1 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX0, vX4, vT, pow_one, e_c_P04, e_c_Q04, e_c_QT04]
theorem xx_0_5 : x0B * x5B = x5B * x0B * tB ^ (frmW 0 5).val := by
  apply bMat_injective
  have hk : (frmW 0 5).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX0, vX5, vT, pow_zero, mul_one, e_c_P05, e_c_Q05]
theorem xx_0_6 : x0B * x6B = x6B * x0B * tB ^ (frmW 0 6).val := by
  apply bMat_injective
  have hk : (frmW 0 6).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX0, vX6, vT, pow_zero, mul_one, e_c_P06, e_c_Q06]
theorem xx_0_7 : x0B * x7B = x7B * x0B * tB ^ (frmW 0 7).val := by
  apply bMat_injective
  have hk : (frmW 0 7).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX0, vX7, vT, pow_zero, mul_one, e_c_P07, e_c_Q07]
theorem xx_1_2 : x1B * x2B = x2B * x1B * tB ^ (frmW 1 2).val := by
  apply bMat_injective
  have hk : (frmW 1 2).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX1, vX2, vT, pow_zero, mul_one, e_c_P12, e_c_Q12]
theorem xx_1_3 : x1B * x3B = x3B * x1B * tB ^ (frmW 1 3).val := by
  apply bMat_injective
  have hk : (frmW 1 3).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX1, vX3, vT, pow_zero, mul_one, e_c_P13, e_c_Q13]
theorem xx_1_4 : x1B * x4B = x4B * x1B * tB ^ (frmW 1 4).val := by
  apply bMat_injective
  have hk : (frmW 1 4).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX1, vX4, vT, pow_zero, mul_one, e_c_P14, e_c_Q14]
theorem xx_1_5 : x1B * x5B = x5B * x1B * tB ^ (frmW 1 5).val := by
  apply bMat_injective
  have hk : (frmW 1 5).val = 1 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX1, vX5, vT, pow_one, e_c_P15, e_c_Q15, e_c_QT15]
theorem xx_1_6 : x1B * x6B = x6B * x1B * tB ^ (frmW 1 6).val := by
  apply bMat_injective
  have hk : (frmW 1 6).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX1, vX6, vT, pow_zero, mul_one, e_c_P16, e_c_Q16]
theorem xx_1_7 : x1B * x7B = x7B * x1B * tB ^ (frmW 1 7).val := by
  apply bMat_injective
  have hk : (frmW 1 7).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX1, vX7, vT, pow_zero, mul_one, e_c_P17, e_c_Q17]
theorem xx_2_3 : x2B * x3B = x3B * x2B * tB ^ (frmW 2 3).val := by
  apply bMat_injective
  have hk : (frmW 2 3).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX2, vX3, vT, pow_zero, mul_one, e_c_P23, e_c_Q23]
theorem xx_2_4 : x2B * x4B = x4B * x2B * tB ^ (frmW 2 4).val := by
  apply bMat_injective
  have hk : (frmW 2 4).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX2, vX4, vT, pow_zero, mul_one, e_c_P24, e_c_Q24]
theorem xx_2_5 : x2B * x5B = x5B * x2B * tB ^ (frmW 2 5).val := by
  apply bMat_injective
  have hk : (frmW 2 5).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX2, vX5, vT, pow_zero, mul_one, e_c_P25, e_c_Q25]
theorem xx_2_6 : x2B * x6B = x6B * x2B * tB ^ (frmW 2 6).val := by
  apply bMat_injective
  have hk : (frmW 2 6).val = 1 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX2, vX6, vT, pow_one, e_c_P26, e_c_Q26, e_c_QT26]
theorem xx_2_7 : x2B * x7B = x7B * x2B * tB ^ (frmW 2 7).val := by
  apply bMat_injective
  have hk : (frmW 2 7).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX2, vX7, vT, pow_zero, mul_one, e_c_P27, e_c_Q27]
theorem xx_3_4 : x3B * x4B = x4B * x3B * tB ^ (frmW 3 4).val := by
  apply bMat_injective
  have hk : (frmW 3 4).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX3, vX4, vT, pow_zero, mul_one, e_c_P34, e_c_Q34]
theorem xx_3_5 : x3B * x5B = x5B * x3B * tB ^ (frmW 3 5).val := by
  apply bMat_injective
  have hk : (frmW 3 5).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX3, vX5, vT, pow_zero, mul_one, e_c_P35, e_c_Q35]
theorem xx_3_6 : x3B * x6B = x6B * x3B * tB ^ (frmW 3 6).val := by
  apply bMat_injective
  have hk : (frmW 3 6).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX3, vX6, vT, pow_zero, mul_one, e_c_P36, e_c_Q36]
theorem xx_3_7 : x3B * x7B = x7B * x3B * tB ^ (frmW 3 7).val := by
  apply bMat_injective
  have hk : (frmW 3 7).val = 1 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX3, vX7, vT, pow_one, e_c_P37, e_c_Q37, e_c_QT37]
theorem xx_4_5 : x4B * x5B = x5B * x4B * tB ^ (frmW 4 5).val := by
  apply bMat_injective
  have hk : (frmW 4 5).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX4, vX5, vT, pow_zero, mul_one, e_c_P45, e_c_Q45]
theorem xx_4_6 : x4B * x6B = x6B * x4B * tB ^ (frmW 4 6).val := by
  apply bMat_injective
  have hk : (frmW 4 6).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX4, vX6, vT, pow_zero, mul_one, e_c_P46, e_c_Q46]
theorem xx_4_7 : x4B * x7B = x7B * x4B * tB ^ (frmW 4 7).val := by
  apply bMat_injective
  have hk : (frmW 4 7).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX4, vX7, vT, pow_zero, mul_one, e_c_P47, e_c_Q47]
theorem xx_5_6 : x5B * x6B = x6B * x5B * tB ^ (frmW 5 6).val := by
  apply bMat_injective
  have hk : (frmW 5 6).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX5, vX6, vT, pow_zero, mul_one, e_c_P56, e_c_Q56]
theorem xx_5_7 : x5B * x7B = x7B * x5B * tB ^ (frmW 5 7).val := by
  apply bMat_injective
  have hk : (frmW 5 7).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX5, vX7, vT, pow_zero, mul_one, e_c_P57, e_c_Q57]
theorem xx_6_7 : x6B * x7B = x7B * x6B * tB ^ (frmW 6 7).val := by
  apply bMat_injective
  have hk : (frmW 6 7).val = 0 := by decide
  rw [hk, map_mul, map_mul, map_mul, map_pow, vX6, vX7, vT, pow_zero, mul_one, e_c_P67, e_c_Q67]
theorem conj_0_0 : m0B * x0B * (m0B)⁻¹ = x0B ^ 1 * x1B ^ 0 * x2B ^ 1 * x3B ^ 0 * x4B ^ 2 * x5B ^ 0 * x6B ^ 0 * x7B ^ 0 * tB ^ 0 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM0, vX0, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac0_0_1, e_c_Ac0_0_2, e_c_R0_0, e_c_L0_0]
theorem conj_0_1 : m0B * x1B * (m0B)⁻¹ = x0B ^ 0 * x1B ^ 2 * x2B ^ 0 * x3B ^ 1 * x4B ^ 0 * x5B ^ 1 * x6B ^ 0 * x7B ^ 0 * tB ^ 0 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM0, vX1, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac0_1_1, e_c_Ac0_1_2, e_c_R0_1, e_c_L0_1]
theorem conj_0_2 : m0B * x2B * (m0B)⁻¹ = x0B ^ 0 * x1B ^ 2 * x2B ^ 0 * x3B ^ 2 * x4B ^ 0 * x5B ^ 1 * x6B ^ 0 * x7B ^ 0 * tB ^ 2 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM0, vX2, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac0_2_1, e_c_Ac0_2_2, e_c_Ac0_2_3, e_c_R0_2, e_c_L0_2]
theorem conj_0_3 : m0B * x3B * (m0B)⁻¹ = x0B ^ 2 * x1B ^ 0 * x2B ^ 1 * x3B ^ 0 * x4B ^ 1 * x5B ^ 0 * x6B ^ 0 * x7B ^ 0 * tB ^ 2 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM0, vX3, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac0_3_1, e_c_Ac0_3_2, e_c_Ac0_3_3, e_c_R0_3, e_c_L0_3]
theorem conj_0_4 : m0B * x4B * (m0B)⁻¹ = x0B ^ 1 * x1B ^ 0 * x2B ^ 0 * x3B ^ 0 * x4B ^ 1 * x5B ^ 0 * x6B ^ 2 * x7B ^ 0 * tB ^ 1 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM0, vX4, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac0_4_1, e_c_Ac0_4_2, e_c_Ac0_4_3, e_c_R0_4, e_c_L0_4]
theorem conj_0_5 : m0B * x5B * (m0B)⁻¹ = x0B ^ 0 * x1B ^ 2 * x2B ^ 0 * x3B ^ 0 * x4B ^ 0 * x5B ^ 2 * x6B ^ 0 * x7B ^ 2 * tB ^ 0 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM0, vX5, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac0_5_1, e_c_Ac0_5_2, e_c_R0_5, e_c_L0_5]
theorem conj_0_6 : m0B * x6B * (m0B)⁻¹ = x0B ^ 0 * x1B ^ 2 * x2B ^ 0 * x3B ^ 0 * x4B ^ 0 * x5B ^ 2 * x6B ^ 0 * x7B ^ 1 * tB ^ 2 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM0, vX6, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac0_6_1, e_c_Ac0_6_2, e_c_Ac0_6_3, e_c_R0_6, e_c_L0_6]
theorem conj_0_7 : m0B * x7B * (m0B)⁻¹ = x0B ^ 2 * x1B ^ 0 * x2B ^ 0 * x3B ^ 0 * x4B ^ 2 * x5B ^ 0 * x6B ^ 2 * x7B ^ 0 * tB ^ 0 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM0, vX7, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac0_7_1, e_c_Ac0_7_2, e_c_R0_7, e_c_L0_7]
theorem conj_1_0 : m1B * x0B * (m1B)⁻¹ = x0B ^ 0 * x1B ^ 0 * x2B ^ 2 * x3B ^ 2 * x4B ^ 1 * x5B ^ 2 * x6B ^ 1 * x7B ^ 1 * tB ^ 2 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM1, vX0, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac1_0_1, e_c_Ac1_0_2, e_c_Ac1_0_3, e_c_Ac1_0_4, e_c_Ac1_0_5, e_c_Ac1_0_6, e_c_R1_0, e_c_L1_0]
theorem conj_1_1 : m1B * x1B * (m1B)⁻¹ = x0B ^ 1 * x1B ^ 2 * x2B ^ 2 * x3B ^ 2 * x4B ^ 1 * x5B ^ 2 * x6B ^ 0 * x7B ^ 0 * tB ^ 0 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM1, vX1, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac1_1_1, e_c_Ac1_1_2, e_c_Ac1_1_3, e_c_Ac1_1_4, e_c_Ac1_1_5, e_c_R1_1, e_c_L1_1]
theorem conj_1_2 : m1B * x2B * (m1B)⁻¹ = x0B ^ 1 * x1B ^ 1 * x2B ^ 1 * x3B ^ 2 * x4B ^ 0 * x5B ^ 0 * x6B ^ 1 * x7B ^ 2 * tB ^ 2 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM1, vX2, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac1_2_1, e_c_Ac1_2_2, e_c_Ac1_2_3, e_c_Ac1_2_4, e_c_Ac1_2_5, e_c_Ac1_2_6, e_c_R1_2, e_c_L1_2]
theorem conj_1_3 : m1B * x3B * (m1B)⁻¹ = x0B ^ 2 * x1B ^ 2 * x2B ^ 0 * x3B ^ 0 * x4B ^ 1 * x5B ^ 1 * x6B ^ 2 * x7B ^ 1 * tB ^ 0 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM1, vX3, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac1_3_1, e_c_Ac1_3_2, e_c_Ac1_3_3, e_c_Ac1_3_4, e_c_Ac1_3_5, e_c_R1_3, e_c_L1_3]
theorem conj_1_4 : m1B * x4B * (m1B)⁻¹ = x0B ^ 2 * x1B ^ 1 * x2B ^ 1 * x3B ^ 1 * x4B ^ 0 * x5B ^ 0 * x6B ^ 1 * x7B ^ 1 * tB ^ 1 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM1, vX4, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac1_4_1, e_c_Ac1_4_2, e_c_Ac1_4_3, e_c_Ac1_4_4, e_c_Ac1_4_5, e_c_Ac1_4_6, e_c_R1_4, e_c_L1_4]
theorem conj_1_5 : m1B * x5B * (m1B)⁻¹ = x0B ^ 1 * x1B ^ 2 * x2B ^ 0 * x3B ^ 0 * x4B ^ 2 * x5B ^ 1 * x6B ^ 2 * x7B ^ 2 * tB ^ 0 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM1, vX5, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac1_5_1, e_c_Ac1_5_2, e_c_Ac1_5_3, e_c_Ac1_5_4, e_c_Ac1_5_5, e_c_R1_5, e_c_L1_5]
theorem conj_1_6 : m1B * x6B * (m1B)⁻¹ = x0B ^ 0 * x1B ^ 0 * x2B ^ 1 * x3B ^ 2 * x4B ^ 1 * x5B ^ 1 * x6B ^ 2 * x7B ^ 1 * tB ^ 2 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM1, vX6, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac1_6_1, e_c_Ac1_6_2, e_c_Ac1_6_3, e_c_Ac1_6_4, e_c_Ac1_6_5, e_c_Ac1_6_6, e_c_R1_6, e_c_L1_6]
theorem conj_1_7 : m1B * x7B * (m1B)⁻¹ = x0B ^ 1 * x1B ^ 1 * x2B ^ 1 * x3B ^ 2 * x4B ^ 1 * x5B ^ 1 * x6B ^ 0 * x7B ^ 0 * tB ^ 0 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply bMat_injective
  simp only [map_mul, map_pow, vM1, vX7, vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vT, sqX0, sqX1, sqX2, sqX3, sqX4, sqX5, sqX6, sqX7, sqT, pow_zero, pow_one, one_mul, mul_one]
  rw [e_c_Ac1_7_1, e_c_Ac1_7_2, e_c_Ac1_7_3, e_c_Ac1_7_4, e_c_Ac1_7_5, e_c_R1_7, e_c_L1_7]

/-- Explicit exponent table for the `A`-type coordinates of the conjugation relations, compared with
the computed exponents `expA` by `tabA_eq`. -/
def tabA : Fin 2 → Fin 8 → Fin 8 → ℕ := ![![![1, 0, 1, 0, 2, 0, 0, 0], ![0, 2, 0, 1, 0, 1, 0, 0], ![0, 2, 0, 2, 0, 1, 0, 0], ![2, 0, 1, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 2, 0], ![0, 2, 0, 0, 0, 2, 0, 2], ![0, 2, 0, 0, 0, 2, 0, 1], ![2, 0, 0, 0, 2, 0, 2, 0]], ![![0, 0, 2, 2, 1, 2, 1, 1], ![1, 2, 2, 2, 1, 2, 0, 0], ![1, 1, 1, 2, 0, 0, 1, 2], ![2, 2, 0, 0, 1, 1, 2, 1], ![2, 1, 1, 1, 0, 0, 1, 1], ![1, 2, 0, 0, 2, 1, 2, 2], ![0, 0, 1, 2, 1, 1, 2, 1], ![1, 1, 1, 2, 1, 1, 0, 0]]]
/-- Explicit exponent table for the `C`-type coordinates, compared with `expC` by `tabC_eq`. -/
def tabC : Fin 2 → Fin 8 → ℕ := ![![0, 0, 2, 2, 1, 0, 2, 0], ![2, 0, 2, 0, 1, 0, 2, 0]]
theorem tabA_eq : ∀ i j k, expA i j k = tabA i j k := by decide +kernel
theorem tabC_eq : ∀ i j, expC vB i j = tabC i j := by decide +kernel

theorem xt_all : ∀ j, xB j * tB = tB * xB j := by
  intro j; fin_cases j
  · exact xt_0
  · exact xt_1
  · exact xt_2
  · exact xt_3
  · exact xt_4
  · exact xt_5
  · exact xt_6
  · exact xt_7
theorem x3_all : ∀ j, xB j ^ 3 = 1 := by
  intro j; fin_cases j
  · exact x3_0
  · exact x3_1
  · exact x3_2
  · exact x3_3
  · exact x3_4
  · exact x3_5
  · exact x3_6
  · exact x3_7
theorem mt_all : ∀ i, mB i * tB = tB * mB i := by
  intro i; fin_cases i
  · exact mt_0
  · exact mt_1
theorem xx_all : ∀ i j : Fin 8, i < j → xB i * xB j = xB j * xB i * tB ^ (frmW i j).val := by
  intro i j h; fin_cases i <;> fin_cases j
  · exact absurd h (by decide)
  · exact xx_0_1
  · exact xx_0_2
  · exact xx_0_3
  · exact xx_0_4
  · exact xx_0_5
  · exact xx_0_6
  · exact xx_0_7
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact xx_1_2
  · exact xx_1_3
  · exact xx_1_4
  · exact xx_1_5
  · exact xx_1_6
  · exact xx_1_7
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact xx_2_3
  · exact xx_2_4
  · exact xx_2_5
  · exact xx_2_6
  · exact xx_2_7
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact xx_3_4
  · exact xx_3_5
  · exact xx_3_6
  · exact xx_3_7
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact xx_4_5
  · exact xx_4_6
  · exact xx_4_7
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact xx_5_6
  · exact xx_5_7
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact xx_6_7
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
theorem conj_all : ∀ i j, mB i * xB j * (mB i)⁻¹ =
    xB 0 ^ expA i j 0 * xB 1 ^ expA i j 1 * xB 2 ^ expA i j 2 * xB 3 ^ expA i j 3 * xB 4 ^ expA i j 4 *
      xB 5 ^ expA i j 5 * xB 6 ^ expA i j 6 * xB 7 ^ expA i j 7 * tB ^ expC vB i j := by
  intro i j
  simp only [tabA_eq, tabC_eq]
  fin_cases i <;> fin_cases j
  · exact conj_0_0
  · exact conj_0_1
  · exact conj_0_2
  · exact conj_0_3
  · exact conj_0_4
  · exact conj_0_5
  · exact conj_0_6
  · exact conj_0_7
  · exact conj_1_0
  · exact conj_1_1
  · exact conj_1_2
  · exact conj_1_3
  · exact conj_1_4
  · exact conj_1_5
  · exact conj_1_6
  · exact conj_1_7

/-- the explicit embedding of `3^{1+8}` into `B` (certificate data of) -/
@[expose] noncomputable def conjB : ConjData CFSG.Blueprint.NativeSporadic.B :=
  conjDataOfRel tB xB mB vB tB3 tB1 x3_all xt_all xx_all mt_all conj_all

end CFSG.LeanEval.Ore.SlpB3

