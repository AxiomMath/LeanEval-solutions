module

public import LeanEval.Ore.Sporadic.MLoc.Cg13.I13P

/-!
# Relations among the words `Y, A, B, E` for `CgLp 13`

Powers (`Y_k`, `A_k`, `E_k`) and relations (`hY`, `hA4`, `hB2`, `hBA`, `hYA`, `hYB`, `hYE`, …) of the
group elements `gw w13_Y`, `gw w13_A`, `gw w13_B`, `gw w13_E`, deduced from the kernel-checked word
equalities `P0, P1, …` of `Cg13.I13P` by `pow_step` / `eq22`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.Cg13.I13

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

theorem Y_1 : gw w13_Y ^ 1 = gw w13_Y := by
  rw [pow_one]

theorem Y_2 : gw w13_Y ^ 2 = gw w13_Y_p2 := by
  exact pow_step (a := 1) (b := 1) Y_1 Y_1 P0

theorem Y_3 : gw w13_Y ^ 3 = gw w13_Y_p3 := by
  exact pow_step (a := 2) (b := 1) Y_2 Y_1 P1

theorem Y_6 : gw w13_Y ^ 6 = gw w13_Y_p6 := by
  exact pow_step (a := 3) (b := 3) Y_3 Y_3 P2

theorem Y_12 : gw w13_Y ^ 12 = gw w13_Y_p12 := by
  exact pow_step (a := 6) (b := 6) Y_6 Y_6 P3

theorem Y_13 : gw w13_Y ^ 13 = gw w13_Y_p13 := by
  exact pow_step (a := 12) (b := 1) Y_12 Y_1 P4

theorem hY : gw w13_Y ^ 13 = 1 := by
  rw [Y_13]; exact gw_nil

theorem hY1 : gw w13_Y ≠ 1 := by
  exact gw_ne_one_of_wl P5

theorem A_1 : gw w13_A ^ 1 = gw w13_A := by
  rw [pow_one]

theorem A_2 : gw w13_A ^ 2 = gw w13_A_p2 := by
  exact pow_step (a := 1) (b := 1) A_1 A_1 P6

theorem A_3 : gw w13_A ^ 3 = gw w13_A_p3 := by
  exact pow_step (a := 2) (b := 1) A_2 A_1 P7

theorem A_4 : gw w13_A ^ 4 = gw w13_A_p4 := by
  exact pow_step (a := 2) (b := 2) A_2 A_2 P8

theorem hA4 : gw w13_A ^ 4 = tGmat := by
  rw [A_4, ← gw_tStarW]
  exact gw_eq_of_wl P9

theorem hB2 : gw w13_B * gw w13_B = 1 := by
  have h := eq2 (a:=w13_B) (b:=w13_B) (c:=[]) P10
  rwa [gw_nil] at h

theorem hBA_ : gw w13_B * gw w13_A = gw w13_A_p3 * gw w13_B := by
  exact eq22 (a:=w13_B) (b:=w13_A) (c:=w13_A_p3) (d:=w13_B) P11

theorem hBA : gw w13_B * gw w13_A = gw w13_A ^ 3 * gw w13_B := by
  rw [A_3]; exact hBA_

theorem hYA : gw w13_Y * gw w13_A = gw w13_A * gw w13_Y := by
  exact eq22 (a:=w13_Y) (b:=w13_A) (c:=w13_A) (d:=w13_Y) P12

theorem hYB : gw w13_Y * gw w13_B = gw w13_B * gw w13_Y := by
  exact eq22 (a:=w13_Y) (b:=w13_B) (c:=w13_B) (d:=w13_Y) P13

theorem hYE : gw w13_Y * gw w13_E = gw w13_E * gw w13_Y := by
  exact eq22 (a:=w13_Y) (b:=w13_E) (c:=w13_E) (d:=w13_Y) P14

theorem E_1 : gw w13_E ^ 1 = gw w13_E := by
  rw [pow_one]

theorem E_2 : gw w13_E ^ 2 = gw w13_E_p2 := by
  exact pow_step (a := 1) (b := 1) E_1 E_1 P15

theorem E_3 : gw w13_E ^ 3 = gw w13_E_p3 := by
  exact pow_step (a := 2) (b := 1) E_2 E_1 P16

theorem hE : gw w13_E ^ 3 = 1 := by
  rw [E_3]; exact gw_nil

theorem hE1 : gw w13_E ≠ 1 := by
  exact gw_ne_one_of_wl P17

theorem hET : gw w13_E * gw tStarW = gw tStarW * gw w13_E := by
  exact eq22 (a:=w13_E) (b:=tStarW) (c:=tStarW) (d:=w13_E) P18

end CFSG.LeanEval.Ore.M.Cg13.I13
