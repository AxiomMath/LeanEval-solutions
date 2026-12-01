module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.D3D42.Data
public import LeanEval.Ore.Sporadic.D3D42.Pair21_22
public import LeanEval.Ore.Sporadic.D3D42.Pair21_23
public import LeanEval.Ore.Sporadic.D3D42.Pair21_24
public import LeanEval.Ore.Sporadic.D3D42.Pair21_25
public import LeanEval.Ore.Sporadic.D3D42.Pair21_26
public import LeanEval.Ore.Sporadic.D3D42.Pair21_27
public import LeanEval.Ore.Sporadic.D3D42.Pair21_28
public import LeanEval.Ore.Sporadic.D3D42.Pair21_29
public import LeanEval.Ore.Sporadic.D3D42.Pair21_30
public import LeanEval.Ore.Sporadic.D3D42.Pair21_31
public import LeanEval.Ore.Sporadic.D3D42.Pair21_32
public import LeanEval.Ore.Sporadic.D3D42.Pair21_33

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

set_option maxRecDepth 100000 in
theorem pairRow_21 : (List.range data.K).all (fun k => !decide (21 < k) || data.pairOK 21 k) = true := by
  rw [List.all_eq_true]
  intro k hk
  rw [List.mem_range] at hk
  have hK : data.K = 34 := rfl
  rw [hK] at hk
  by_cases h : 21 < k
  · simp only [h, decide_true, Bool.not_true, Bool.false_or]
    interval_cases k
    · exact pair_21_22
    · exact pair_21_23
    · exact pair_21_24
    · exact pair_21_25
    · exact pair_21_26
    · exact pair_21_27
    · exact pair_21_28
    · exact pair_21_29
    · exact pair_21_30
    · exact pair_21_31
    · exact pair_21_32
    · exact pair_21_33
  · simp [h]

end CFSG.LeanEval.Ore.CertKit.D3D42
