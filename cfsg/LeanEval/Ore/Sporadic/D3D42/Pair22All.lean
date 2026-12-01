module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.D3D42.Data
public import LeanEval.Ore.Sporadic.D3D42.Pair22_23
public import LeanEval.Ore.Sporadic.D3D42.Pair22_24
public import LeanEval.Ore.Sporadic.D3D42.Pair22_25
public import LeanEval.Ore.Sporadic.D3D42.Pair22_26
public import LeanEval.Ore.Sporadic.D3D42.Pair22_27
public import LeanEval.Ore.Sporadic.D3D42.Pair22_28
public import LeanEval.Ore.Sporadic.D3D42.Pair22_29
public import LeanEval.Ore.Sporadic.D3D42.Pair22_30
public import LeanEval.Ore.Sporadic.D3D42.Pair22_31
public import LeanEval.Ore.Sporadic.D3D42.Pair22_32
public import LeanEval.Ore.Sporadic.D3D42.Pair22_33

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

set_option maxRecDepth 100000 in
theorem pairRow_22 : (List.range data.K).all (fun k => !decide (22 < k) || data.pairOK 22 k) = true := by
  rw [List.all_eq_true]
  intro k hk
  rw [List.mem_range] at hk
  have hK : data.K = 34 := rfl
  rw [hK] at hk
  by_cases h : 22 < k
  · simp only [h, decide_true, Bool.not_true, Bool.false_or]
    interval_cases k
    · exact pair_22_23
    · exact pair_22_24
    · exact pair_22_25
    · exact pair_22_26
    · exact pair_22_27
    · exact pair_22_28
    · exact pair_22_29
    · exact pair_22_30
    · exact pair_22_31
    · exact pair_22_32
    · exact pair_22_33
  · simp [h]

end CFSG.LeanEval.Ore.CertKit.D3D42
