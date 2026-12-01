module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Id5A.IdP

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Id5A

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

theorem inv_x5a : gw c5_x5ai = (gw c5_x5a)⁻¹ := by
  exact gw_inv_of_wl P0

theorem hdx : gw c5_d * gw c5_x5a = gw c5_x5ai * gw c5_d := by
  exact eq22 (a:=c5_d) (b:=c5_x5a) (c:=c5_x5ai) (d:=c5_d) P1

theorem hcd : gw c5_cd * gw c5_d = gw tStarW * gw c5_cd := by
  exact eq22 (a:=c5_cd) (b:=c5_d) (c:=tStarW) (d:=c5_cd) P2

theorem x5a_1 : gw c5_x5a ^ 1 = gw c5_x5a := by
  rw [pow_one]

theorem x5a_2 : gw c5_x5a ^ 2 = gw c5_x5a_p2 := by
  exact pow_step (a := 1) (b := 1) x5a_1 x5a_1 P3

theorem x5a_4 : gw c5_x5a ^ 4 = gw c5_x5a_p4 := by
  exact pow_step (a := 2) (b := 2) x5a_2 x5a_2 P4

theorem x5a_5 : gw c5_x5a ^ 5 = gw c5_x5a_p5 := by
  exact pow_step (a := 4) (b := 1) x5a_4 x5a_1 P5

theorem x5a_five : gw c5_x5a ^ 5 = 1 := by
  rw [x5a_5]; exact gw_nil

theorem x5a_ne : gw c5_x5a ≠ 1 := by
  exact gw_ne_one_of_wl P6

theorem y11_1 : gw c5_y11 ^ 1 = gw c5_y11 := by
  rw [pow_one]

theorem y11_2 : gw c5_y11 ^ 2 = gw c5_y11_p2 := by
  exact pow_step (a := 1) (b := 1) y11_1 y11_1 P7

theorem y11_4 : gw c5_y11 ^ 4 = gw c5_y11_p4 := by
  exact pow_step (a := 2) (b := 2) y11_2 y11_2 P8

theorem y11_5 : gw c5_y11 ^ 5 = gw c5_y11_p5 := by
  exact pow_step (a := 4) (b := 1) y11_4 y11_1 P9

theorem y11_10 : gw c5_y11 ^ 10 = gw c5_y11_p10 := by
  exact pow_step (a := 5) (b := 5) y11_5 y11_5 P10

theorem y11_11 : gw c5_y11 ^ 11 = gw c5_y11_p11 := by
  exact pow_step (a := 10) (b := 1) y11_10 y11_1 P11

theorem y11_eleven : gw c5_y11 ^ 11 = 1 := by
  rw [y11_11]; exact gw_nil

theorem y11_ne : gw c5_y11 ≠ 1 := by
  exact gw_ne_one_of_wl P12

theorem y11_x5a_comm : gw c5_y11 * gw c5_x5a = gw c5_x5a * gw c5_y11 := by
  exact eq22 (a:=c5_y11) (b:=c5_x5a) (c:=c5_x5a) (d:=c5_y11) P13

end CFSG.LeanEval.Ore.M.C5B.Id5A
