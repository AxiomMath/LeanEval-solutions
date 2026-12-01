module

public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_0
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_1
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_2
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_3
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_4
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_5
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_6
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_7
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_8
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_9
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_10
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_11
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_12
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_13
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_14
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_15
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_16
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_17
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_18
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_19
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_20
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_21
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_22
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_23
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_24
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_25
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_26
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_27
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_28
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_29
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_30
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_31
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_32
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_33
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_34
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_35
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_36
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_37
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_38
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_39
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_40
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_41
public import LeanEval.Ore.Sporadic.HNCls.KWEq.KWEq_42

/-! `kW_eq` from the generated per-`j` kernel checks (`HNData/gen_kweq.py`). -/

public section

namespace CFSG.LeanEval.Ore.HNCls

open _root_.Ore.HNFix

theorem kW_eq : ∀ j : Fin 43, wordPerm (kW j) = wordPerm (Ej j) := by
  intro j
  fin_cases j
  · exact kweq_0
  · exact kweq_1
  · exact kweq_2
  · exact kweq_3
  · exact kweq_4
  · exact kweq_5
  · exact kweq_6
  · exact kweq_7
  · exact kweq_8
  · exact kweq_9
  · exact kweq_10
  · exact kweq_11
  · exact kweq_12
  · exact kweq_13
  · exact kweq_14
  · exact kweq_15
  · exact kweq_16
  · exact kweq_17
  · exact kweq_18
  · exact kweq_19
  · exact kweq_20
  · exact kweq_21
  · exact kweq_22
  · exact kweq_23
  · exact kweq_24
  · exact kweq_25
  · exact kweq_26
  · exact kweq_27
  · exact kweq_28
  · exact kweq_29
  · exact kweq_30
  · exact kweq_31
  · exact kweq_32
  · exact kweq_33
  · exact kweq_34
  · exact kweq_35
  · exact kweq_36
  · exact kweq_37
  · exact kweq_38
  · exact kweq_39
  · exact kweq_40
  · exact kweq_41
  · exact kweq_42

end CFSG.LeanEval.Ore.HNCls
