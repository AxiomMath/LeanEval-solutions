module

public import LeanEval.Ore.Sporadic.B.SlpB3.Fact
public import LeanEval.Ore.Sporadic.B.SlpB3.JChk
public import LeanEval.Ore.Sporadic.B.SlpB3.JWf
public import LeanEval.Ore.Sporadic.B.SlpB3.JRankChk
public import Certificates.Kernel.BabyMonster.FiveA.RankLin
public import Certificates.Kernel.BabyMonster.ChainN
public import CFSG.Monster.Existence.BabyW2Classes

/-!
# `J = x_3^2 x_5^2 x_6^2 x_7^2 t^2 · m_W`: order 2, `rank (J - 1) = 2048` (a 2B involution)
-/

public section

namespace CFSG.LeanEval.Ore.SlpB3

open CFSG.KC.BM CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Monster.B.Primes.Native
  CertificateChecks.KernelBM.FiveA

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem e_J1 : stripMat CFSG.KC.BM.SB3.Xs3 * stripMat CFSG.KC.BM.SB3.Xs5 = stripMat CFSG.KC.BM.SB3.J1 :=
  mul1 CFSG.KC.BM.SB3.wf_Xs3 CFSG.KC.BM.SB3.wf_Xs5 (by bm_strips4 CFSG.KC.BM.SB3.c_J1 69)
theorem e_J2 : stripMat CFSG.KC.BM.SB3.J1 * stripMat CFSG.KC.BM.SB3.Xs6 = stripMat CFSG.KC.BM.SB3.J2 :=
  mul1 CFSG.KC.BM.SB3.wf_J1 CFSG.KC.BM.SB3.wf_Xs6 (by bm_strips4 CFSG.KC.BM.SB3.c_J2 69)
theorem e_J3 : stripMat CFSG.KC.BM.SB3.J2 * stripMat CFSG.KC.BM.SB3.Xs7 = stripMat CFSG.KC.BM.SB3.J3 :=
  mul1 CFSG.KC.BM.SB3.wf_J2 CFSG.KC.BM.SB3.wf_Xs7 (by bm_strips4 CFSG.KC.BM.SB3.c_J3 69)
theorem e_J4 : stripMat CFSG.KC.BM.SB3.J3 * stripMat CFSG.KC.BM.SB3.T2 = stripMat CFSG.KC.BM.SB3.J4 :=
  mul1 CFSG.KC.BM.SB3.wf_J3 CFSG.KC.BM.SB3.wf_T2 (by bm_strips4 CFSG.KC.BM.SB3.c_J4 69)
theorem e_J5 : stripMat CFSG.KC.BM.SB3.J4 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.J5 :=
  mul1 CFSG.KC.BM.SB3.wf_J4 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_J5 69)
theorem e_J6 : stripMat CFSG.KC.BM.SB3.J5 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.J6 :=
  mul1 CFSG.KC.BM.SB3.wf_J5 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_J6 69)
theorem e_J7 : stripMat CFSG.KC.BM.SB3.J6 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.J7 :=
  mul1 CFSG.KC.BM.SB3.wf_J6 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_J7 69)
theorem e_J8 : stripMat CFSG.KC.BM.SB3.J7 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.J8 :=
  mul1 CFSG.KC.BM.SB3.wf_J7 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_J8 69)
theorem e_J9 : stripMat CFSG.KC.BM.SB3.J8 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.J9 :=
  mul1 CFSG.KC.BM.SB3.wf_J8 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_J9 69)
theorem e_J10 : stripMat CFSG.KC.BM.SB3.J9 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.J10 :=
  mul1 CFSG.KC.BM.SB3.wf_J9 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_J10 69)
theorem e_J11 : stripMat CFSG.KC.BM.SB3.J10 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.J11 :=
  mul1 CFSG.KC.BM.SB3.wf_J10 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_J11 69)
theorem e_J12 : stripMat CFSG.KC.BM.SB3.J11 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.J12 :=
  mul1 CFSG.KC.BM.SB3.wf_J11 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_J12 69)
theorem e_J13 : stripMat CFSG.KC.BM.SB3.J12 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.J13 :=
  mul1 CFSG.KC.BM.SB3.wf_J12 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_J13 69)
theorem e_J14 : stripMat CFSG.KC.BM.SB3.J13 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.J14 :=
  mul1 CFSG.KC.BM.SB3.wf_J13 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_J14 69)
theorem e_J15 : stripMat CFSG.KC.BM.SB3.J14 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.J15 :=
  mul1 CFSG.KC.BM.SB3.wf_J14 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_J15 69)
theorem e_J16 : stripMat CFSG.KC.BM.SB3.J15 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.J16 :=
  mul1 CFSG.KC.BM.SB3.wf_J15 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_J16 69)
theorem e_J17 : stripMat CFSG.KC.BM.SB3.J16 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.J17 :=
  mul1 CFSG.KC.BM.SB3.wf_J16 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_J17 69)
theorem e_J18 : stripMat CFSG.KC.BM.SB3.J17 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.J18 :=
  mul1 CFSG.KC.BM.SB3.wf_J17 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_J18 69)
theorem e_J19 : stripMat CFSG.KC.BM.SB3.J18 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.J19 :=
  mul1 CFSG.KC.BM.SB3.wf_J18 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_J19 69)
theorem e_J20 : stripMat CFSG.KC.BM.SB3.J19 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.J20 :=
  mul1 CFSG.KC.BM.SB3.wf_J19 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_J20 69)
theorem e_J21 : stripMat CFSG.KC.BM.SB3.J20 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.J21 :=
  mul1 CFSG.KC.BM.SB3.wf_J20 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_J21 69)

theorem e_Jsq : stripMat CFSG.KC.BM.SB3.J21 * stripMat CFSG.KC.BM.SB3.J21 = 1 :=
  one1 CFSG.KC.BM.SB3.wf_J21 CFSG.KC.BM.SB3.wf_J21 (by bm_strips4 CFSG.KC.BM.SB3.c_Jsq 69)

theorem rank_J : (stripMat CFSG.KC.BM.SB3.J21 - 1).rank = 2048 :=
  rank_sub_one_of_cert (by norm_num) CFSG.KC.BM.SB3.wf_J21 CFSG.KC.BM.SB3.wf_PrkJ CFSG.KC.BM.SB3.wf_RrkJ
    (by bm_stripsx CFSG.KC.BM.SB3.rkJ_ 69) CFSG.KC.BM.SB3.shape_rkJ CFSG.KC.BM.SB3.ech_rkJ

/-- the lift of `j0` -/
@[expose] noncomputable def j0wB : CFSG.Blueprint.NativeSporadic.B :=
  x3B ^ 2 * x5B ^ 2 * x6B ^ 2 * x7B ^ 2 * tB ^ 2 * m0B * m1B * m0B * m1B * m1B * m1B * m1B * m1B * m0B * m0B * m1B * m1B * m1B * m0B * m1B * m1B * m0B

theorem bMat_j0wB : bMat j0wB = stripMat CFSG.KC.BM.SB3.J21 := by
  unfold j0wB
  simp only [map_mul, map_pow, vX3, vX5, vX6, vX7, vT, vM0, vM1, sqX3, sqX5, sqX6, sqX7, sqT]
  rw [e_J1, e_J2, e_J3, e_J4, e_J5, e_J6, e_J7, e_J8, e_J9, e_J10, e_J11, e_J12, e_J13, e_J14, e_J15, e_J16, e_J17, e_J18, e_J19, e_J20, e_J21]
