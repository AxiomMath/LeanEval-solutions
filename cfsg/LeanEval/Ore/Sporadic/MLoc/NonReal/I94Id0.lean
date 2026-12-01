module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.I94P

/-!
# NonReal: powers of the order-94 generators

Step lemmas `G0_k : gw w94_G0 ^ k = gw w94_G0_pk` (via `pow_step` and the identities `P_i`), assembling the data (`hCs`, `hSY`, …) required by `mem_of_data_2p`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.NonReal.I94

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

theorem hCs : gw w94_Cs * gw w94_S * (gw w94_Cs)⁻¹ = tGmat := by
  refine conj_of_comm ?_
  rw [← gw_tStarW]
  exact eq22 (a:=w94_Cs) (b:=w94_S) (c:=tStarW) (d:=w94_Cs) P0

theorem hSY : gw w94_S * gw w94_Y = gw w94_Y * gw w94_S := by
  exact eq22 (a:=w94_S) (b:=w94_Y) (c:=w94_Y) (d:=w94_S) P1

theorem Y_1 : gw w94_Y ^ 1 = gw w94_Y := by
  rw [pow_one]

theorem Y_2 : gw w94_Y ^ 2 = gw w94_Y_p2 := by
  exact pow_step (a := 1) (b := 1) Y_1 Y_1 P2

theorem Y_4 : gw w94_Y ^ 4 = gw w94_Y_p4 := by
  exact pow_step (a := 2) (b := 2) Y_2 Y_2 P3

theorem Y_5 : gw w94_Y ^ 5 = gw w94_Y_p5 := by
  exact pow_step (a := 4) (b := 1) Y_4 Y_1 P4

theorem Y_10 : gw w94_Y ^ 10 = gw w94_Y_p10 := by
  exact pow_step (a := 5) (b := 5) Y_5 Y_5 P5

theorem Y_20 : gw w94_Y ^ 20 = gw w94_Y_p20 := by
  exact pow_step (a := 10) (b := 10) Y_10 Y_10 P6

theorem Y_21 : gw w94_Y ^ 21 = gw w94_Y_p21 := by
  exact pow_step (a := 20) (b := 1) Y_20 Y_1 P7

theorem Y_11 : gw w94_Y ^ 11 = gw w94_Y_p11 := by
  exact pow_step (a := 10) (b := 1) Y_10 Y_1 P8

theorem Y_22 : gw w94_Y ^ 22 = gw w94_Y_p22 := by
  exact pow_step (a := 11) (b := 11) Y_11 Y_11 P9

theorem Y_23 : gw w94_Y ^ 23 = gw w94_Y_p23 := by
  exact pow_step (a := 22) (b := 1) Y_22 Y_1 P10

theorem Y_46 : gw w94_Y ^ 46 = gw w94_Y_p46 := by
  exact pow_step (a := 23) (b := 23) Y_23 Y_23 P11

theorem Y_47 : gw w94_Y ^ 47 = gw w94_Y_p47 := by
  exact pow_step (a := 46) (b := 1) Y_46 Y_1 P12

theorem hY : gw w94_Y ^ 47 = 1 := by
  rw [Y_47]; exact gw_nil

theorem hY1 : gw w94_Y ≠ 1 := by
  exact gw_ne_one_of_wl P13

theorem hSN : gw w94_S * gw w94_N = gw w94_N * gw w94_S := by
  exact eq22 (a:=w94_S) (b:=w94_N) (c:=w94_N) (d:=w94_S) P14

theorem hNY : gw w94_N * gw w94_Y * (gw w94_N)⁻¹ = gw w94_Y ^ 21 := by
  refine conj_of_comm ?_
  rw [Y_21]
  exact eq22 (a:=w94_N) (b:=w94_Y) (c:=w94_Y_p21) (d:=w94_N) P15

theorem inv_X : gw w94_Xi = (gw w94_X)⁻¹ := by
  exact gw_inv_of_wl P16

theorem inv_Yc : gw w94_Yci = (gw w94_Yc)⁻¹ := by
  exact gw_inv_of_wl P17

theorem comm_G : ⁅gw w94_X, gw w94_Yc⁆ = gw w94_G := by
  rw [commutatorElement_def, ← inv_X, ← inv_Yc]
  exact eq4 (a:=w94_X) (b:=w94_Yc) (c:=w94_Xi) (d:=w94_Yci) (e:=w94_G) P18

theorem mem_G : gw w94_G ∈ commutatorSet Gmat := by
  exact ⟨_, _, comm_G⟩

theorem G_1 : gw w94_G ^ 1 = gw w94_G := by
  rw [pow_one]

theorem G_2 : gw w94_G ^ 2 = gw w94_G_p2 := by
  exact pow_step (a := 1) (b := 1) G_1 G_1 P19

theorem G_4 : gw w94_G ^ 4 = gw w94_G_p4 := by
  exact pow_step (a := 2) (b := 2) G_2 G_2 P20

theorem G_5 : gw w94_G ^ 5 = gw w94_G_p5 := by
  exact pow_step (a := 4) (b := 1) G_4 G_1 P21

theorem G_10 : gw w94_G ^ 10 = gw w94_G_p10 := by
  exact pow_step (a := 5) (b := 5) G_5 G_5 P22

theorem G_11 : gw w94_G ^ 11 = gw w94_G_p11 := by
  exact pow_step (a := 10) (b := 1) G_10 G_1 P23

theorem G_22 : gw w94_G ^ 22 = gw w94_G_p22 := by
  exact pow_step (a := 11) (b := 11) G_11 G_11 P24

theorem G_23 : gw w94_G ^ 23 = gw w94_G_p23 := by
  exact pow_step (a := 22) (b := 1) G_22 G_1 P25

theorem G_46 : gw w94_G ^ 46 = gw w94_G_p46 := by
  exact pow_step (a := 23) (b := 23) G_23 G_23 P26

theorem G_47 : gw w94_G ^ 47 = gw w94_G_p47 := by
  exact pow_step (a := 46) (b := 1) G_46 G_1 P27

theorem G_94 : gw w94_G ^ 94 = gw w94_G_p94 := by
  exact pow_step (a := 47) (b := 47) G_47 G_47 P28

theorem hg0p : gw w94_G ^ 94 = 1 := by
  rw [G_94]; exact gw_nil

theorem hCg : gw w94_Cgc * gw w94_G ^ 47 * (gw w94_Cgc)⁻¹ = tGmat := by
  have h : gw w94_Cgc * gw w94_G_p47 = gw tStarW * gw w94_Cgc := eq22 (a:=w94_Cgc) (b:=w94_G_p47) (c:=tStarW) (d:=w94_Cgc) P29
  rw [gw_tStarW, ← G_47] at h
  exact conj_of_comm h

theorem hg02 : gw w94_G ^ 2 ≠ 1 := by
  rw [G_2]
  exact gw_ne_one_of_wl P30

end CFSG.LeanEval.Ore.M.NonReal.I94
