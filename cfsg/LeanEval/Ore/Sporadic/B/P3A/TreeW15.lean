module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT15F

/-!
# Tree commutator witness 15 (`regS 37 * treeQ' gC gD (tree 15)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_10e : stripMat A_10e * stripMat W_10e = stripMat S0 * stripMat Q_10e * (stripMat W_10e * stripMat A_10e) := by
  rw [(mul1 (C := SQ_10e) wf_S0 wf_Q_10e (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_10e 69)), (mul1 (C := AW_10e) wf_A_10e wf_W_10e (by bm_strips4 CFSG.KC.BM.P3A.c_AW_10e 69)), (mul1 (C := WA_10e) wf_W_10e wf_A_10e (by bm_strips4 CFSG.KC.BM.P3A.c_WA_10e 69))]
  exact ((mul1 (C := AW_10e) wf_SQ_10e wf_WA_10e (by bm_strips4 CFSG.KC.BM.P3A.c_G_10e 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_15 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU15, 6, gTV15, 3) := by
  rw [← reg_q_15]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 962) (w := regS 987) ?_
  rw [vR_A_10e, vR_W_10e, v_S0, vR_Q_10e]
  exact comm_10e

end CFSG.LeanEval.Ore.P3AG
