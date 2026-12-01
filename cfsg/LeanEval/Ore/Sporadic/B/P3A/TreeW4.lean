module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.P3A.TreeAux
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.B.P3A.TreeRegs
public import LeanEval.Ore.Sporadic.B.P3A.FWf
public import LeanEval.Ore.Sporadic.B.P3A.FCheck
public import LeanEval.Ore.Sporadic.B.P3A.GT4F

/-!
# Tree commutator witness 4 (`regS 37 * treeQ' gC gD (tree 4)` is a commutator)
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem comm_8g : stripMat A_8g * stripMat W_8g = stripMat S0 * stripMat Q_8g * (stripMat W_8g * stripMat A_8g) := by
  rw [(mul1 (C := SQ_8g) wf_S0 wf_Q_8g (by bm_strips4 CFSG.KC.BM.P3A.c_SQ_8g 69)), (mul1 (C := AW_8g) wf_A_8g wf_W_8g (by bm_strips4 CFSG.KC.BM.P3A.c_AW_8g 69)), (mul1 (C := WA_8g) wf_W_8g wf_A_8g (by bm_strips4 CFSG.KC.BM.P3A.c_WA_8g 69))]
  exact ((mul1 (C := AW_8g) wf_SQ_8g wf_WA_8g (by bm_strips4 CFSG.KC.BM.P3A.c_G_8g 69))).symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem wit_4 : ∃ a w : CFSG.Blueprint.NativeSporadic.B,
    ⁅a, w⁆ = regS 37 * treeQ' gC gD (gTU4, 6, gTV4, 7) := by
  rw [← reg_q_4]
  obtain ⟨v_S0, -, -⟩ := regsPre_bMat
  refine wit_aux (a := regS 408) (w := regS 437) ?_
  rw [vR_A_8g, vR_W_8g, v_S0, vR_Q_8g]
  exact comm_8g

end CFSG.LeanEval.Ore.P3AG
