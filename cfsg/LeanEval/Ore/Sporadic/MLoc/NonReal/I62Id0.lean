module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.I62P

/-!
# NonReal: powers of the order-62 generators

Step lemmas `G0_k : gw w62_G0 ^ k = gw w62_G0_pk` (via `pow_step` and the identities `P_i`), assembling the data (`hCs`, `hSY`, …) required by `mem_of_data_2p`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.NonReal.I62

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

theorem hCs : gw w62_Cs * gw w62_S * (gw w62_Cs)⁻¹ = tGmat := by
  refine conj_of_comm ?_
  rw [← gw_tStarW]
  exact eq22 (a:=w62_Cs) (b:=w62_S) (c:=tStarW) (d:=w62_Cs) P0

theorem hSY : gw w62_S * gw w62_Y = gw w62_Y * gw w62_S := by
  exact eq22 (a:=w62_S) (b:=w62_Y) (c:=w62_Y) (d:=w62_S) P1

theorem Y_1 : gw w62_Y ^ 1 = gw w62_Y := by
  rw [pow_one]

theorem Y_2 : gw w62_Y ^ 2 = gw w62_Y_p2 := by
  exact pow_step (a := 1) (b := 1) Y_1 Y_1 P2

theorem Y_4 : gw w62_Y ^ 4 = gw w62_Y_p4 := by
  exact pow_step (a := 2) (b := 2) Y_2 Y_2 P3

theorem Y_8 : gw w62_Y ^ 8 = gw w62_Y_p8 := by
  exact pow_step (a := 4) (b := 4) Y_4 Y_4 P4

theorem Y_9 : gw w62_Y ^ 9 = gw w62_Y_p9 := by
  exact pow_step (a := 8) (b := 1) Y_8 Y_1 P5

theorem Y_3 : gw w62_Y ^ 3 = gw w62_Y_p3 := by
  exact pow_step (a := 2) (b := 1) Y_2 Y_1 P6

theorem Y_6 : gw w62_Y ^ 6 = gw w62_Y_p6 := by
  exact pow_step (a := 3) (b := 3) Y_3 Y_3 P7

theorem Y_7 : gw w62_Y ^ 7 = gw w62_Y_p7 := by
  exact pow_step (a := 6) (b := 1) Y_6 Y_1 P8

theorem Y_14 : gw w62_Y ^ 14 = gw w62_Y_p14 := by
  exact pow_step (a := 7) (b := 7) Y_7 Y_7 P9

theorem Y_15 : gw w62_Y ^ 15 = gw w62_Y_p15 := by
  exact pow_step (a := 14) (b := 1) Y_14 Y_1 P10

theorem Y_30 : gw w62_Y ^ 30 = gw w62_Y_p30 := by
  exact pow_step (a := 15) (b := 15) Y_15 Y_15 P11

theorem Y_31 : gw w62_Y ^ 31 = gw w62_Y_p31 := by
  exact pow_step (a := 30) (b := 1) Y_30 Y_1 P12

theorem hY : gw w62_Y ^ 31 = 1 := by
  rw [Y_31]; exact gw_nil

theorem hY1 : gw w62_Y ≠ 1 := by
  exact gw_ne_one_of_wl P13

theorem hSN : gw w62_S * gw w62_N = gw w62_N * gw w62_S := by
  exact eq22 (a:=w62_S) (b:=w62_N) (c:=w62_N) (d:=w62_S) P14

theorem hNY : gw w62_N * gw w62_Y * (gw w62_N)⁻¹ = gw w62_Y ^ 9 := by
  refine conj_of_comm ?_
  rw [Y_9]
  exact eq22 (a:=w62_N) (b:=w62_Y) (c:=w62_Y_p9) (d:=w62_N) P15

theorem inv_X : gw w62_Xi = (gw w62_X)⁻¹ := by
  exact gw_inv_of_wl P16

theorem inv_Yc : gw w62_Yci = (gw w62_Yc)⁻¹ := by
  exact gw_inv_of_wl P17

theorem comm_G : ⁅gw w62_X, gw w62_Yc⁆ = gw w62_G := by
  rw [commutatorElement_def, ← inv_X, ← inv_Yc]
  exact eq4 (a:=w62_X) (b:=w62_Yc) (c:=w62_Xi) (d:=w62_Yci) (e:=w62_G) P18

theorem mem_G : gw w62_G ∈ commutatorSet Gmat := by
  exact ⟨_, _, comm_G⟩

theorem G_1 : gw w62_G ^ 1 = gw w62_G := by
  rw [pow_one]

theorem G_2 : gw w62_G ^ 2 = gw w62_G_p2 := by
  exact pow_step (a := 1) (b := 1) G_1 G_1 P19

theorem G_3 : gw w62_G ^ 3 = gw w62_G_p3 := by
  exact pow_step (a := 2) (b := 1) G_2 G_1 P20

theorem G_6 : gw w62_G ^ 6 = gw w62_G_p6 := by
  exact pow_step (a := 3) (b := 3) G_3 G_3 P21

theorem G_7 : gw w62_G ^ 7 = gw w62_G_p7 := by
  exact pow_step (a := 6) (b := 1) G_6 G_1 P22

theorem G_14 : gw w62_G ^ 14 = gw w62_G_p14 := by
  exact pow_step (a := 7) (b := 7) G_7 G_7 P23

theorem G_15 : gw w62_G ^ 15 = gw w62_G_p15 := by
  exact pow_step (a := 14) (b := 1) G_14 G_1 P24

theorem G_30 : gw w62_G ^ 30 = gw w62_G_p30 := by
  exact pow_step (a := 15) (b := 15) G_15 G_15 P25

theorem G_31 : gw w62_G ^ 31 = gw w62_G_p31 := by
  exact pow_step (a := 30) (b := 1) G_30 G_1 P26

theorem G_62 : gw w62_G ^ 62 = gw w62_G_p62 := by
  exact pow_step (a := 31) (b := 31) G_31 G_31 P27

theorem hg0p : gw w62_G ^ 62 = 1 := by
  rw [G_62]; exact gw_nil

theorem hCg : gw w62_Cgc * gw w62_G ^ 31 * (gw w62_Cgc)⁻¹ = tGmat := by
  have h : gw w62_Cgc * gw w62_G_p31 = gw tStarW * gw w62_Cgc := eq22 (a:=w62_Cgc) (b:=w62_G_p31) (c:=tStarW) (d:=w62_Cgc) P28
  rw [gw_tStarW, ← G_31] at h
  exact conj_of_comm h

theorem hg02 : gw w62_G ^ 2 ≠ 1 := by
  rw [G_2]
  exact gw_ne_one_of_wl P29

end CFSG.LeanEval.Ore.M.NonReal.I62
