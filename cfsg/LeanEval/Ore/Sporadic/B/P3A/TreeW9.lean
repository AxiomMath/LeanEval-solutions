module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT9F

/-!
# Tree commutator witness 9 (`regS 37 * treeQ' gC gD (tree 9)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_2e : stripMat A_2e * stripMat W_2e = stripMat S0 * stripMat Q_2e * (stripMat W_2e * stripMat A_2e) := by
  rw [(mul1 (C := SQ_2e) wf_S0 wf_Q_2e (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_2e 69)), (mul1 (C := AW_2e) wf_A_2e wf_W_2e (by bm_strips4 CFSG.KC.BM.P3A.c_AW_2e 69)), (mul1 (C := WA_2e) wf_W_2e wf_A_2e (by bm_strips4 CFSG.KC.BM.P3A.c_WA_2e 69))]
  exact ((mul1 (C := AW_2e) wf_SQ_2e wf_WA_2e (by bm_strips4 CFSG.KC.BM.P3A.c_G_2e 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_9 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU9, 6, gTV9, 15) := by
  rw [← reg_q_9]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 649) (w := regS 678) ?_
  rw [vR_A_2e, vR_W_2e, v_S0, vR_Q_2e]
  exact comm_2e

end CFSG.LeanEval.Ore.P3AG
