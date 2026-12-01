module

public import LeanEval.Ore.Sporadic.B.SlpB3.Fact
public import LeanEval.Ore.Sporadic.B.SlpB3S9.S9Wf
public import LeanEval.Ore.Sporadic.B.SlpB3S9.S9Check0
public import LeanEval.Ore.Sporadic.B.SlpB3S9.S9Check1
public import LeanEval.Ore.Sporadic.B.SlpB3S9.S9Check2

public section

namespace CFSG.LeanEval.Ore.SlpB3

open CFSG.KC.BM CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.B3B

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem e_c_M0i : stripMat CFSG.KC.BM.SB3.M0 * stripMat CFSG.KC.BM.SB3.M0i = 1 :=
  one1 CFSG.KC.BM.SB3.wf_M0 CFSG.KC.BM.SB3.wf_M0i (by bm_strips4 CFSG.KC.BM.SB3.c_M0i 69)
theorem e_c_M1i : stripMat CFSG.KC.BM.SB3.M1 * stripMat CFSG.KC.BM.SB3.M1i = 1 :=
  one1 CFSG.KC.BM.SB3.wf_M1 CFSG.KC.BM.SB3.wf_M1i (by bm_strips4 CFSG.KC.BM.SB3.c_M1i 69)
theorem e_c_S9a0 : stripMat CFSG.KC.BM.SB3.Xs0 * stripMat CFSG.KC.BM.SB3.Xs4 = stripMat CFSG.KC.BM.SB3.S9a0 :=
  mul1 CFSG.KC.BM.SB3.wf_Xs0 CFSG.KC.BM.SB3.wf_Xs4 (by bm_strips4 CFSG.KC.BM.SB3.c_S9a0 69)
theorem e_c_S9a1 : stripMat CFSG.KC.BM.SB3.S9a0 * stripMat CFSG.KC.BM.SB3.X5 = stripMat CFSG.KC.BM.SB3.S9a1 :=
  mul1 CFSG.KC.BM.SB3.wf_S9a0 CFSG.KC.BM.SB3.wf_X5 (by bm_strips4 CFSG.KC.BM.SB3.c_S9a1 69)
theorem e_c_S9a2 : stripMat CFSG.KC.BM.SB3.S9a1 * stripMat CFSG.KC.BM.SB3.Xs7 = stripMat CFSG.KC.BM.SB3.S9a2 :=
  mul1 CFSG.KC.BM.SB3.wf_S9a1 CFSG.KC.BM.SB3.wf_Xs7 (by bm_strips4 CFSG.KC.BM.SB3.c_S9a2 69)
theorem e_c_S9a3 : stripMat CFSG.KC.BM.SB3.S9a2 * stripMat CFSG.KC.BM.SB3.T = stripMat CFSG.KC.BM.SB3.S9a3 :=
  mul1 CFSG.KC.BM.SB3.wf_S9a2 CFSG.KC.BM.SB3.wf_T (by bm_strips4 CFSG.KC.BM.SB3.c_S9a3 69)
theorem e_c_S9b0 : stripMat CFSG.KC.BM.SB3.S9a3 * stripMat CFSG.KC.BM.SB3.M1i = stripMat CFSG.KC.BM.SB3.S9b0 :=
  mul1 CFSG.KC.BM.SB3.wf_S9a3 CFSG.KC.BM.SB3.wf_M1i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b0 69)
theorem e_c_S9b1 : stripMat CFSG.KC.BM.SB3.S9b0 * stripMat CFSG.KC.BM.SB3.M1i = stripMat CFSG.KC.BM.SB3.S9b1 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b0 CFSG.KC.BM.SB3.wf_M1i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b1 69)
theorem e_c_S9b2 : stripMat CFSG.KC.BM.SB3.S9b1 * stripMat CFSG.KC.BM.SB3.M0i = stripMat CFSG.KC.BM.SB3.S9b2 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b1 CFSG.KC.BM.SB3.wf_M0i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b2 69)
theorem e_c_S9b3 : stripMat CFSG.KC.BM.SB3.S9b2 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.S9b3 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b2 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b3 69)
theorem e_c_S9b4 : stripMat CFSG.KC.BM.SB3.S9b3 * stripMat CFSG.KC.BM.SB3.M0i = stripMat CFSG.KC.BM.SB3.S9b4 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b3 CFSG.KC.BM.SB3.wf_M0i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b4 69)
theorem e_c_S9b5 : stripMat CFSG.KC.BM.SB3.S9b4 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.S9b5 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b4 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b5 69)
theorem e_c_S9b6 : stripMat CFSG.KC.BM.SB3.S9b5 * stripMat CFSG.KC.BM.SB3.M0i = stripMat CFSG.KC.BM.SB3.S9b6 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b5 CFSG.KC.BM.SB3.wf_M0i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b6 69)
theorem e_c_S9b7 : stripMat CFSG.KC.BM.SB3.S9b6 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.S9b7 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b6 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b7 69)
theorem e_c_S9b8 : stripMat CFSG.KC.BM.SB3.S9b7 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.S9b8 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b7 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b8 69)
theorem e_c_S9b9 : stripMat CFSG.KC.BM.SB3.S9b8 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.S9b9 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b8 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b9 69)
theorem e_c_S9b10 : stripMat CFSG.KC.BM.SB3.S9b9 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.S9b10 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b9 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b10 69)
theorem e_c_S9b11 : stripMat CFSG.KC.BM.SB3.S9b10 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.S9b11 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b10 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b11 69)
theorem e_c_S9b12 : stripMat CFSG.KC.BM.SB3.S9b11 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.S9b12 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b11 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b12 69)
theorem e_c_S9b13 : stripMat CFSG.KC.BM.SB3.S9b12 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.S9b13 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b12 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b13 69)
theorem e_c_S9b14 : stripMat CFSG.KC.BM.SB3.S9b13 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.S9b14 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b13 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b14 69)
theorem e_c_S9b15 : stripMat CFSG.KC.BM.SB3.S9b14 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.S9b15 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b14 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b15 69)
theorem e_c_S9b16 : stripMat CFSG.KC.BM.SB3.S9b15 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.S9b16 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b15 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b16 69)
theorem e_c_S9b17 : stripMat CFSG.KC.BM.SB3.S9b16 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.S9b17 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b16 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b17 69)
theorem e_c_S9b18 : stripMat CFSG.KC.BM.SB3.S9b17 * stripMat CFSG.KC.BM.SB3.M0i = stripMat CFSG.KC.BM.SB3.S9b18 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b17 CFSG.KC.BM.SB3.wf_M0i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b18 69)
theorem e_c_S9b19 : stripMat CFSG.KC.BM.SB3.S9b18 * stripMat CFSG.KC.BM.SB3.M1i = stripMat CFSG.KC.BM.SB3.S9b19 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b18 CFSG.KC.BM.SB3.wf_M1i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b19 69)
theorem e_c_S9b20 : stripMat CFSG.KC.BM.SB3.S9b19 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.S9b20 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b19 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b20 69)
theorem e_c_S9b21 : stripMat CFSG.KC.BM.SB3.S9b20 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.S9b21 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b20 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b21 69)
theorem e_c_S9b22 : stripMat CFSG.KC.BM.SB3.S9b21 * stripMat CFSG.KC.BM.SB3.M1i = stripMat CFSG.KC.BM.SB3.S9b22 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b21 CFSG.KC.BM.SB3.wf_M1i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b22 69)
theorem e_c_S9b23 : stripMat CFSG.KC.BM.SB3.S9b22 * stripMat CFSG.KC.BM.SB3.M0i = stripMat CFSG.KC.BM.SB3.S9b23 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b22 CFSG.KC.BM.SB3.wf_M0i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b23 69)
theorem e_c_S9b24 : stripMat CFSG.KC.BM.SB3.S9b23 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.S9b24 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b23 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b24 69)
theorem e_c_S9b25 : stripMat CFSG.KC.BM.SB3.S9b24 * stripMat CFSG.KC.BM.SB3.M0 = stripMat CFSG.KC.BM.SB3.S9b25 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b24 CFSG.KC.BM.SB3.wf_M0 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b25 69)
theorem e_c_S9b26 : stripMat CFSG.KC.BM.SB3.S9b25 * stripMat CFSG.KC.BM.SB3.M1i = stripMat CFSG.KC.BM.SB3.S9b26 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b25 CFSG.KC.BM.SB3.wf_M1i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b26 69)
theorem e_c_S9b27 : stripMat CFSG.KC.BM.SB3.S9b26 * stripMat CFSG.KC.BM.SB3.M0i = stripMat CFSG.KC.BM.SB3.S9b27 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b26 CFSG.KC.BM.SB3.wf_M0i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b27 69)
theorem e_c_S9b28 : stripMat CFSG.KC.BM.SB3.S9b27 * stripMat CFSG.KC.BM.SB3.M0i = stripMat CFSG.KC.BM.SB3.S9b28 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b27 CFSG.KC.BM.SB3.wf_M0i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b28 69)
theorem e_c_S9b29 : stripMat CFSG.KC.BM.SB3.S9b28 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.S9b29 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b28 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b29 69)
theorem e_c_S9b30 : stripMat CFSG.KC.BM.SB3.S9b29 * stripMat CFSG.KC.BM.SB3.M0i = stripMat CFSG.KC.BM.SB3.S9b30 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b29 CFSG.KC.BM.SB3.wf_M0i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b30 69)
theorem e_c_S9b31 : stripMat CFSG.KC.BM.SB3.S9b30 * stripMat CFSG.KC.BM.SB3.M1i = stripMat CFSG.KC.BM.SB3.S9b31 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b30 CFSG.KC.BM.SB3.wf_M1i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b31 69)
theorem e_c_S9b32 : stripMat CFSG.KC.BM.SB3.S9b31 * stripMat CFSG.KC.BM.SB3.M0i = stripMat CFSG.KC.BM.SB3.S9b32 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b31 CFSG.KC.BM.SB3.wf_M0i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b32 69)
theorem e_c_S9b33 : stripMat CFSG.KC.BM.SB3.S9b32 * stripMat CFSG.KC.BM.SB3.M0i = stripMat CFSG.KC.BM.SB3.S9b33 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b32 CFSG.KC.BM.SB3.wf_M0i (by bm_strips4 CFSG.KC.BM.SB3.c_S9b33 69)
theorem e_c_S9b34 : stripMat CFSG.KC.BM.SB3.S9b33 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.S9b34 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b33 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b34 69)
theorem e_c_S9b35 : stripMat CFSG.KC.BM.SB3.S9b34 * stripMat CFSG.KC.BM.SB3.M1 = stripMat CFSG.KC.BM.SB3.S9b35 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b34 CFSG.KC.BM.SB3.wf_M1 (by bm_strips4 CFSG.KC.BM.SB3.c_S9b35 69)
theorem e_c_S9p2 : stripMat CFSG.KC.BM.SB3.S9b35 * stripMat CFSG.KC.BM.SB3.S9b35 = stripMat CFSG.KC.BM.SB3.S9p2 :=
  mul1 CFSG.KC.BM.SB3.wf_S9b35 CFSG.KC.BM.SB3.wf_S9b35 (by bm_strips4 CFSG.KC.BM.SB3.c_S9p2 69)
theorem e_c_S9p4 : stripMat CFSG.KC.BM.SB3.S9p2 * stripMat CFSG.KC.BM.SB3.S9p2 = stripMat CFSG.KC.BM.SB3.S9p4 :=
  mul1 CFSG.KC.BM.SB3.wf_S9p2 CFSG.KC.BM.SB3.wf_S9p2 (by bm_strips4 CFSG.KC.BM.SB3.c_S9p4 69)
theorem e_c_S9p8 : stripMat CFSG.KC.BM.SB3.S9p4 * stripMat CFSG.KC.BM.SB3.S9p4 = stripMat CFSG.KC.BM.SB3.S9p8 :=
  mul1 CFSG.KC.BM.SB3.wf_S9p4 CFSG.KC.BM.SB3.wf_S9p4 (by bm_strips4 CFSG.KC.BM.SB3.c_S9p8 69)
theorem e_c_S9p9 : stripMat CFSG.KC.BM.SB3.S9p8 * stripMat CFSG.KC.BM.SB3.S9b35 = 1 :=
  one1 CFSG.KC.BM.SB3.wf_S9p8 CFSG.KC.BM.SB3.wf_S9b35 (by bm_strips4 CFSG.KC.BM.SB3.c_S9p9 69)

end CFSG.LeanEval.Ore.SlpB3
