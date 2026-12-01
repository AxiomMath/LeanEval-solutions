module

public import LeanEval.Ore.Sporadic.B.P3A.RegLog
public import LeanEval.Ore.Sporadic.B.P3A.CheckT0
public import LeanEval.Ore.Sporadic.B.P3A.CheckT1
public import LeanEval.Ore.Sporadic.B.P3A.CheckT2
public import LeanEval.Ore.Sporadic.B.P3A.CheckT3
public import LeanEval.Ore.Sporadic.B.P3A.CheckT4
public import LeanEval.Ore.Sporadic.B.P3A.CheckT5
public import LeanEval.Ore.Sporadic.B.P3A.CheckT6
public import LeanEval.Ore.Sporadic.B.P3A.CheckT7
public import LeanEval.Ore.Sporadic.B.P3A.WfT
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check0
public import CFSG.Certificates.Kernel.BabyMonster.Seeds.Check2
public import LeanEval.Ore.Sporadic.B.P3A.Prog
public import LeanEval.Ore.Sporadic.B.P3A.Wf
public import LeanEval.Ore.Sporadic.B.P3A.Check0
public import LeanEval.Ore.Sporadic.B.P3A.Check1
public import LeanEval.Ore.Sporadic.B.P3A.Check2
public import LeanEval.Ore.Sporadic.B.P3A.Check3
public import LeanEval.Ore.Sporadic.B.P3A.Check4
public import LeanEval.Ore.Sporadic.B.P3A.Check5
public import LeanEval.Ore.Sporadic.B.P3A.Check6
public import LeanEval.Ore.Sporadic.B.P3A.Check7
public import LeanEval.Ore.Sporadic.B.P3A.Check8
public import LeanEval.Ore.Sporadic.B.P3A.Check9
public import LeanEval.Ore.Sporadic.B.P3A.Check10
public import LeanEval.Ore.Sporadic.B.P3A.Check11
public import LeanEval.Ore.Sporadic.B.P3A.Check12
public import LeanEval.Ore.Sporadic.B.P3A.Check13
public import LeanEval.Ore.Sporadic.B.P3A.Check14
public import LeanEval.Ore.Sporadic.B.P3A.Check15
public import LeanEval.Ore.Sporadic.B.P3A.Check16
public import LeanEval.Ore.Sporadic.B.P3A.Check17
public import LeanEval.Ore.Sporadic.B.P3A.Check18
public import LeanEval.Ore.Sporadic.B.P3A.Check19
public import LeanEval.Ore.Sporadic.B.P3A.Check20
public import LeanEval.Ore.Sporadic.B.P3A.Check21
public import LeanEval.Ore.Sporadic.B.P3A.Check22
public import LeanEval.Ore.Sporadic.B.P3A.Check23
public import LeanEval.Ore.Sporadic.B.P3A.Check24
public import LeanEval.Ore.Sporadic.B.P3A.Check25
public import LeanEval.Ore.Sporadic.B.P3A.Check26
public import LeanEval.Ore.Sporadic.B.P3A.Check27
public import LeanEval.Ore.Sporadic.B.P3A.Check28
public import LeanEval.Ore.Sporadic.B.P3A.Check29
public import LeanEval.Ore.Sporadic.B.P3A.Check30
public import LeanEval.Ore.Sporadic.B.P3A.Check31
public import LeanEval.Ore.Sporadic.B.P3A.Check32
public import LeanEval.Ore.Sporadic.B.P3A.Check33
public import LeanEval.Ore.Sporadic.B.P3A.Check34
public import LeanEval.Ore.Sporadic.B.P3A.Check35
public import LeanEval.Ore.Sporadic.B.P3A.Check36
public import LeanEval.Ore.Sporadic.B.P3A.Check37
public import LeanEval.Ore.Sporadic.B.P3A.Check38
public import LeanEval.Ore.Sporadic.B.P3A.Check39
public import LeanEval.Ore.Sporadic.B.P3A.Check40
public import LeanEval.Ore.Sporadic.B.P3A.Check41
public import LeanEval.Ore.Sporadic.B.P3A.Check42
public import LeanEval.Ore.Sporadic.B.P3A.Check43
public import LeanEval.Ore.Sporadic.B.P3A.Check44
public import LeanEval.Ore.Sporadic.B.P3A.Check45
public import LeanEval.Ore.Sporadic.B.P3A.Check46
public import LeanEval.Ore.Sporadic.B.P3A.Check47
public import LeanEval.Ore.Sporadic.B.P3A.Check48
public import LeanEval.Ore.Sporadic.B.P3A.Check49
public import LeanEval.Ore.Sporadic.B.P3A.Check50
public import LeanEval.Ore.Sporadic.B.P3A.Check51
public import LeanEval.Ore.Sporadic.B.P3A.Check52
public import LeanEval.Ore.Sporadic.B.P3A.Check53

public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.Reg CFSG.KC.BM.P3A CFSG.Monster.B.Primes.Native CFSG.Monster.B CFSG.Monster.B.Pinned

theorem regsTree_ok : RegsOK (prog) [(1, some Seeds.A1), (2, some Seeds.A2)] true [211, 213, 236, 266, 268, 291, 308, 310, 331, 359, 361, 382, 518, 520, 543, 565, 567, 584, 406, 408, 437, 461, 463, 490, 601, 603, 626, 647, 649, 678, 700, 702, 729, 751, 753, 782, 805, 807, 830, 858, 860, 881, 903, 905, 934, 960, 962, 987, 1014, 1016, 1041, 1060, 1062, 1087]
    [CFSG.KC.BM.P3A.Q_4f, CFSG.KC.BM.P3A.A_4f, CFSG.KC.BM.P3A.W_4f, CFSG.KC.BM.P3A.Q_4g, CFSG.KC.BM.P3A.A_4g, CFSG.KC.BM.P3A.W_4g, CFSG.KC.BM.P3A.Q_4h, CFSG.KC.BM.P3A.A_4h, CFSG.KC.BM.P3A.t331, CFSG.KC.BM.P3A.Q_4i, CFSG.KC.BM.P3A.A_4i, CFSG.KC.BM.P3A.W_4i, CFSG.KC.BM.P3A.Q_8e, CFSG.KC.BM.P3A.A_8e, CFSG.KC.BM.P3A.t543, CFSG.KC.BM.P3A.Q_8f, CFSG.KC.BM.P3A.A_8f, CFSG.KC.BM.P3A.W_8f, CFSG.KC.BM.P3A.Q_8g, CFSG.KC.BM.P3A.A_8g, CFSG.KC.BM.P3A.t437, CFSG.KC.BM.P3A.Q_20b, CFSG.KC.BM.P3A.A_20b, CFSG.KC.BM.P3A.t490, CFSG.KC.BM.P3A.Q_2d, CFSG.KC.BM.P3A.A_2d, CFSG.KC.BM.P3A.t626, CFSG.KC.BM.P3A.Q_2e, CFSG.KC.BM.P3A.A_2e, CFSG.KC.BM.P3A.W_2e, CFSG.KC.BM.P3A.Q_2f, CFSG.KC.BM.P3A.A_2f, CFSG.KC.BM.P3A.W_2f, CFSG.KC.BM.P3A.Q_4j, CFSG.KC.BM.P3A.A_4j, CFSG.KC.BM.P3A.W_4j, CFSG.KC.BM.P3A.Q_8h, CFSG.KC.BM.P3A.A_8h, CFSG.KC.BM.P3A.W_8h, CFSG.KC.BM.P3A.Q_10c, CFSG.KC.BM.P3A.A_10c, CFSG.KC.BM.P3A.t881, CFSG.KC.BM.P3A.Q_10d, CFSG.KC.BM.P3A.A_10d, CFSG.KC.BM.P3A.t934, CFSG.KC.BM.P3A.Q_10e, CFSG.KC.BM.P3A.A_10e, CFSG.KC.BM.P3A.W_10e, CFSG.KC.BM.P3A.Q_14b, CFSG.KC.BM.P3A.A_14b, CFSG.KC.BM.P3A.t1041, CFSG.KC.BM.P3A.Q_14c, CFSG.KC.BM.P3A.A_14c, CFSG.KC.BM.P3A.W_14c] := by
  bm_reg_log [CFSG.KC.BM.P3A, CFSG.KC.BM.Seeds]

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem vR_Q_4f : bMat (regS 211) = stripMat Q_4f := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 0 (by norm_num)

theorem vR_A_4f : bMat (regS 213) = stripMat A_4f := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 1 (by norm_num)

theorem vR_W_4f : bMat (regS 236) = stripMat W_4f := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 2 (by norm_num)

theorem vR_Q_4g : bMat (regS 266) = stripMat Q_4g := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 3 (by norm_num)

theorem vR_A_4g : bMat (regS 268) = stripMat A_4g := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 4 (by norm_num)

theorem vR_W_4g : bMat (regS 291) = stripMat W_4g := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 5 (by norm_num)

theorem vR_Q_4h : bMat (regS 308) = stripMat Q_4h := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 6 (by norm_num)

theorem vR_A_4h : bMat (regS 310) = stripMat A_4h := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 7 (by norm_num)

theorem vR_W_4h : bMat (regS 331) = stripMat t331 := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 8 (by norm_num)

theorem vR_Q_4i : bMat (regS 359) = stripMat Q_4i := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 9 (by norm_num)

theorem vR_A_4i : bMat (regS 361) = stripMat A_4i := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 10 (by norm_num)

theorem vR_W_4i : bMat (regS 382) = stripMat W_4i := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 11 (by norm_num)

theorem vR_Q_8e : bMat (regS 518) = stripMat Q_8e := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 12 (by norm_num)

theorem vR_A_8e : bMat (regS 520) = stripMat A_8e := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 13 (by norm_num)

theorem vR_W_8e : bMat (regS 543) = stripMat t543 := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 14 (by norm_num)

theorem vR_Q_8f : bMat (regS 565) = stripMat Q_8f := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 15 (by norm_num)

theorem vR_A_8f : bMat (regS 567) = stripMat A_8f := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 16 (by norm_num)

theorem vR_W_8f : bMat (regS 584) = stripMat W_8f := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 17 (by norm_num)

theorem vR_Q_8g : bMat (regS 406) = stripMat Q_8g := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 18 (by norm_num)

theorem vR_A_8g : bMat (regS 408) = stripMat A_8g := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 19 (by norm_num)

theorem vR_W_8g : bMat (regS 437) = stripMat t437 := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 20 (by norm_num)

theorem vR_Q_20b : bMat (regS 461) = stripMat Q_20b := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 21 (by norm_num)

theorem vR_A_20b : bMat (regS 463) = stripMat A_20b := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 22 (by norm_num)

theorem vR_W_20b : bMat (regS 490) = stripMat t490 := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 23 (by norm_num)

theorem vR_Q_2d : bMat (regS 601) = stripMat Q_2d := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 24 (by norm_num)

theorem vR_A_2d : bMat (regS 603) = stripMat A_2d := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 25 (by norm_num)

theorem vR_W_2d : bMat (regS 626) = stripMat t626 := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 26 (by norm_num)

theorem vR_Q_2e : bMat (regS 647) = stripMat Q_2e := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 27 (by norm_num)

theorem vR_A_2e : bMat (regS 649) = stripMat A_2e := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 28 (by norm_num)

theorem vR_W_2e : bMat (regS 678) = stripMat W_2e := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 29 (by norm_num)

theorem vR_Q_2f : bMat (regS 700) = stripMat Q_2f := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 30 (by norm_num)

theorem vR_A_2f : bMat (regS 702) = stripMat A_2f := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 31 (by norm_num)

theorem vR_W_2f : bMat (regS 729) = stripMat W_2f := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 32 (by norm_num)

theorem vR_Q_4j : bMat (regS 751) = stripMat Q_4j := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 33 (by norm_num)

theorem vR_A_4j : bMat (regS 753) = stripMat A_4j := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 34 (by norm_num)

theorem vR_W_4j : bMat (regS 782) = stripMat W_4j := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 35 (by norm_num)

theorem vR_Q_8h : bMat (regS 805) = stripMat Q_8h := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 36 (by norm_num)

theorem vR_A_8h : bMat (regS 807) = stripMat A_8h := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 37 (by norm_num)

theorem vR_W_8h : bMat (regS 830) = stripMat W_8h := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 38 (by norm_num)

theorem vR_Q_10c : bMat (regS 858) = stripMat Q_10c := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 39 (by norm_num)

theorem vR_A_10c : bMat (regS 860) = stripMat A_10c := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 40 (by norm_num)

theorem vR_W_10c : bMat (regS 881) = stripMat t881 := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 41 (by norm_num)

theorem vR_Q_10d : bMat (regS 903) = stripMat Q_10d := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 42 (by norm_num)

theorem vR_A_10d : bMat (regS 905) = stripMat A_10d := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 43 (by norm_num)

theorem vR_W_10d : bMat (regS 934) = stripMat t934 := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 44 (by norm_num)

theorem vR_Q_10e : bMat (regS 960) = stripMat Q_10e := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 45 (by norm_num)

theorem vR_A_10e : bMat (regS 962) = stripMat A_10e := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 46 (by norm_num)

theorem vR_W_10e : bMat (regS 987) = stripMat W_10e := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 47 (by norm_num)

theorem vR_Q_14b : bMat (regS 1014) = stripMat Q_14b := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 48 (by norm_num)

theorem vR_A_14b : bMat (regS 1016) = stripMat A_14b := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 49 (by norm_num)

theorem vR_W_14b : bMat (regS 1041) = stripMat t1041 := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 50 (by norm_num)

theorem vR_Q_14c : bMat (regS 1060) = stripMat Q_14c := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 51 (by norm_num)

theorem vR_A_14c : bMat (regS 1062) = stripMat A_14c := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 52 (by norm_num)

theorem vR_W_14c : bMat (regS 1087) = stripMat W_14c := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsTree_ok 53 (by norm_num)

end CFSG.LeanEval.Ore.P3A
