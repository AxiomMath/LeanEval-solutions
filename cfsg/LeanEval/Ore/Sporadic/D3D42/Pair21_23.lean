module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.D3D42.Data
public import LeanEval.Ore.Sporadic.D3D42.PairSplit
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_0
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_1
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_2
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_3
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_4
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_5
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_6
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_7
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_8
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_9
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_10
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_11
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_12
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_13
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_14
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_15
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_16
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_17
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_18
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_19
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_20
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_21
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_22
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_23
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_24
public import LeanEval.Ore.Sporadic.D3D42.PC21_23_25

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

set_option maxRecDepth 100000 in
theorem pair_21_23 : data.pairOK 21 23 = true := by
  refine CertData.pairOK_of_chunks data rfl 21 23 32 (by norm_num) ?_
  intro c
  match c with
    | 0 => exact pc_21_23_0
    | 1 => exact pc_21_23_1
    | 2 => exact pc_21_23_2
    | 3 => exact pc_21_23_3
    | 4 => exact pc_21_23_4
    | 5 => exact pc_21_23_5
    | 6 => exact pc_21_23_6
    | 7 => exact pc_21_23_7
    | 8 => exact pc_21_23_8
    | 9 => exact pc_21_23_9
    | 10 => exact pc_21_23_10
    | 11 => exact pc_21_23_11
    | 12 => exact pc_21_23_12
    | 13 => exact pc_21_23_13
    | 14 => exact pc_21_23_14
    | 15 => exact pc_21_23_15
    | 16 => exact pc_21_23_16
    | 17 => exact pc_21_23_17
    | 18 => exact pc_21_23_18
    | 19 => exact pc_21_23_19
    | 20 => exact pc_21_23_20
    | 21 => exact pc_21_23_21
    | 22 => exact pc_21_23_22
    | 23 => exact pc_21_23_23
    | 24 => exact pc_21_23_24
    | 25 => exact pc_21_23_25
    | n + 26 =>
      have : ((data.cfgK 21 23).Ts 0).length ≤ 32 * (n + 26) := by
        have h : ((data.cfgK 21 23).Ts 0).length = 819 := by decide +kernel
        omega
      simp [List.drop_eq_nil_of_le this]

end CFSG.LeanEval.Ore.CertKit.D3D42
