module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.D3D42.Data
public import LeanEval.Ore.Sporadic.D3D42.PairSplit
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_0
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_1
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_2
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_3
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_4
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_5
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_6
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_7
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_8
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_9
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_10
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_11
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_12
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_13
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_14
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_15
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_16
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_17
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_18
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_19
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_20
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_21
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_22
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_23
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_24
public import LeanEval.Ore.Sporadic.D3D42.PC21_22_25

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

set_option maxRecDepth 100000 in
theorem pair_21_22 : data.pairOK 21 22 = true := by
  refine CertData.pairOK_of_chunks data rfl 21 22 32 (by norm_num) ?_
  intro c
  match c with
    | 0 => exact pc_21_22_0
    | 1 => exact pc_21_22_1
    | 2 => exact pc_21_22_2
    | 3 => exact pc_21_22_3
    | 4 => exact pc_21_22_4
    | 5 => exact pc_21_22_5
    | 6 => exact pc_21_22_6
    | 7 => exact pc_21_22_7
    | 8 => exact pc_21_22_8
    | 9 => exact pc_21_22_9
    | 10 => exact pc_21_22_10
    | 11 => exact pc_21_22_11
    | 12 => exact pc_21_22_12
    | 13 => exact pc_21_22_13
    | 14 => exact pc_21_22_14
    | 15 => exact pc_21_22_15
    | 16 => exact pc_21_22_16
    | 17 => exact pc_21_22_17
    | 18 => exact pc_21_22_18
    | 19 => exact pc_21_22_19
    | 20 => exact pc_21_22_20
    | 21 => exact pc_21_22_21
    | 22 => exact pc_21_22_22
    | 23 => exact pc_21_22_23
    | 24 => exact pc_21_22_24
    | 25 => exact pc_21_22_25
    | n + 26 =>
      have : ((data.cfgK 21 22).Ts 0).length ≤ 32 * (n + 26) := by
        have h : ((data.cfgK 21 22).Ts 0).length = 819 := by decide +kernel
        omega
      simp [List.drop_eq_nil_of_le this]

end CFSG.LeanEval.Ore.CertKit.D3D42
