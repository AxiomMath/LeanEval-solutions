module

public import LeanEval.Ore.Sporadic.MLoc.Cg17.I17P

/-!
# Relations among the words `Y, R, S` for `CgLp 17`

Powers and relations (`hY`, `hR2`, `hS2`, `hYR`, `hYS`, `hSR`, …) of `gw w17_Y`, `gw w17_R`,
`gw w17_S`, deduced from the word equalities `P0, P1, …` of `Cg17.I17P`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.Cg17.I17

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

theorem Y_1 : gw w17_Y ^ 1 = gw w17_Y := by
  rw [pow_one]

theorem Y_2 : gw w17_Y ^ 2 = gw w17_Y_p2 := by
  exact pow_step (a := 1) (b := 1) Y_1 Y_1 P0

theorem Y_4 : gw w17_Y ^ 4 = gw w17_Y_p4 := by
  exact pow_step (a := 2) (b := 2) Y_2 Y_2 P1

theorem Y_8 : gw w17_Y ^ 8 = gw w17_Y_p8 := by
  exact pow_step (a := 4) (b := 4) Y_4 Y_4 P2

theorem Y_16 : gw w17_Y ^ 16 = gw w17_Y_p16 := by
  exact pow_step (a := 8) (b := 8) Y_8 Y_8 P3

theorem Y_17 : gw w17_Y ^ 17 = gw w17_Y_p17 := by
  exact pow_step (a := 16) (b := 1) Y_16 Y_1 P4

theorem hY : gw w17_Y ^ 17 = 1 := by
  rw [Y_17]; exact gw_nil

theorem hY1 : gw w17_Y ≠ 1 := by
  exact gw_ne_one_of_wl P5

theorem hR2 : gw w17_R * gw w17_R = tGmat := by
  rw [← gw_tStarW]
  exact eq2 (a:=w17_R) (b:=w17_R) (c:=tStarW) P6

theorem hR3 : gw w17_R * tGmat = gw w17_R3 := by
  rw [← gw_tStarW]
  exact eq2 (a:=w17_R) (b:=tStarW) (c:=w17_R3) P7

theorem hS2 : gw w17_S * gw w17_S = 1 := by
  have h := eq2 (a:=w17_S) (b:=w17_S) (c:=[]) P8
  rwa [gw_nil] at h

theorem hYR : gw w17_Y * gw w17_R = gw w17_R * gw w17_Y := by
  exact eq22 (a:=w17_Y) (b:=w17_R) (c:=w17_R) (d:=w17_Y) P9

theorem hYS : gw w17_Y * gw w17_S = gw w17_S * gw w17_Y := by
  exact eq22 (a:=w17_Y) (b:=w17_S) (c:=w17_S) (d:=w17_Y) P10

theorem hSR : gw w17_S * gw w17_R = gw w17_R3 * gw w17_S := by
  exact eq22 (a:=w17_S) (b:=w17_R) (c:=w17_R3) (d:=w17_S) P11

end CFSG.LeanEval.Ore.M.Cg17.I17
