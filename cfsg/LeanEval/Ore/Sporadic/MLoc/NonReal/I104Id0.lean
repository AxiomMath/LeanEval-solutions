module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.I104P

/-!
# NonReal: powers of the order-104 generators

Step lemmas `G0_k : gw w104_G0 ^ k = gw w104_G0_pk` and the analogous lemmas for the other generators, via `pow_step` and the identities `P_i`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.NonReal.I104

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

theorem G0_1 : gw w104_G0 ^ 1 = gw w104_G0 := by
  rw [pow_one]

theorem G0_2 : gw w104_G0 ^ 2 = gw w104_G0_p2 := by
  exact pow_step (a := 1) (b := 1) G0_1 G0_1 P0

theorem G0_4 : gw w104_G0 ^ 4 = gw w104_G0_p4 := by
  exact pow_step (a := 2) (b := 2) G0_2 G0_2 P1

theorem G0_8 : gw w104_G0 ^ 8 = gw w104_G0_p8 := by
  exact pow_step (a := 4) (b := 4) G0_4 G0_4 P2

theorem G0_16 : gw w104_G0 ^ 16 = gw w104_G0_p16 := by
  exact pow_step (a := 8) (b := 8) G0_8 G0_8 P3

theorem G0_17 : gw w104_G0 ^ 17 = gw w104_G0_p17 := by
  exact pow_step (a := 16) (b := 1) G0_16 G0_1 P4

theorem G0_34 : gw w104_G0 ^ 34 = gw w104_G0_p34 := by
  exact pow_step (a := 17) (b := 17) G0_17 G0_17 P5

theorem G0_35 : gw w104_G0 ^ 35 = gw w104_G0_p35 := by
  exact pow_step (a := 34) (b := 1) G0_34 G0_1 P6

theorem G0_5 : gw w104_G0 ^ 5 = gw w104_G0_p5 := by
  exact pow_step (a := 4) (b := 1) G0_4 G0_1 P7

theorem G0_10 : gw w104_G0 ^ 10 = gw w104_G0_p10 := by
  exact pow_step (a := 5) (b := 5) G0_5 G0_5 P8

theorem G0_20 : gw w104_G0 ^ 20 = gw w104_G0_p20 := by
  exact pow_step (a := 10) (b := 10) G0_10 G0_10 P9

theorem G0_40 : gw w104_G0 ^ 40 = gw w104_G0_p40 := by
  exact pow_step (a := 20) (b := 20) G0_20 G0_20 P10

theorem G0_3 : gw w104_G0 ^ 3 = gw w104_G0_p3 := by
  exact pow_step (a := 2) (b := 1) G0_2 G0_1 P11

theorem G0_6 : gw w104_G0 ^ 6 = gw w104_G0_p6 := by
  exact pow_step (a := 3) (b := 3) G0_3 G0_3 P12

theorem G0_12 : gw w104_G0 ^ 12 = gw w104_G0_p12 := by
  exact pow_step (a := 6) (b := 6) G0_6 G0_6 P13

theorem G0_13 : gw w104_G0 ^ 13 = gw w104_G0_p13 := by
  exact pow_step (a := 12) (b := 1) G0_12 G0_1 P14

theorem G0_26 : gw w104_G0 ^ 26 = gw w104_G0_p26 := by
  exact pow_step (a := 13) (b := 13) G0_13 G0_13 P15

theorem G0_52 : gw w104_G0 ^ 52 = gw w104_G0_p52 := by
  exact pow_step (a := 26) (b := 26) G0_26 G0_26 P16

theorem G0_7 : gw w104_G0 ^ 7 = gw w104_G0_p7 := by
  exact pow_step (a := 6) (b := 1) G0_6 G0_1 P17

theorem G0_14 : gw w104_G0 ^ 14 = gw w104_G0_p14 := by
  exact pow_step (a := 7) (b := 7) G0_7 G0_7 P18

theorem G0_15 : gw w104_G0 ^ 15 = gw w104_G0_p15 := by
  exact pow_step (a := 14) (b := 1) G0_14 G0_1 P19

theorem G0_30 : gw w104_G0 ^ 30 = gw w104_G0_p30 := by
  exact pow_step (a := 15) (b := 15) G0_15 G0_15 P20

theorem G0_31 : gw w104_G0 ^ 31 = gw w104_G0_p31 := by
  exact pow_step (a := 30) (b := 1) G0_30 G0_1 P21

theorem G0_62 : gw w104_G0 ^ 62 = gw w104_G0_p62 := by
  exact pow_step (a := 31) (b := 31) G0_31 G0_31 P22

theorem G0_63 : gw w104_G0 ^ 63 = gw w104_G0_p63 := by
  exact pow_step (a := 62) (b := 1) G0_62 G0_1 P23

theorem G0_32 : gw w104_G0 ^ 32 = gw w104_G0_p32 := by
  exact pow_step (a := 16) (b := 16) G0_16 G0_16 P24

theorem G0_64 : gw w104_G0 ^ 64 = gw w104_G0_p64 := by
  exact pow_step (a := 32) (b := 32) G0_32 G0_32 P25

theorem G0_65 : gw w104_G0 ^ 65 = gw w104_G0_p65 := by
  exact pow_step (a := 64) (b := 1) G0_64 G0_1 P26

theorem G0_9 : gw w104_G0 ^ 9 = gw w104_G0_p9 := by
  exact pow_step (a := 8) (b := 1) G0_8 G0_1 P27

theorem G0_18 : gw w104_G0 ^ 18 = gw w104_G0_p18 := by
  exact pow_step (a := 9) (b := 9) G0_9 G0_9 P28

theorem G0_36 : gw w104_G0 ^ 36 = gw w104_G0_p36 := by
  exact pow_step (a := 18) (b := 18) G0_18 G0_18 P29

theorem G0_37 : gw w104_G0 ^ 37 = gw w104_G0_p37 := by
  exact pow_step (a := 36) (b := 1) G0_36 G0_1 P30

theorem G0_74 : gw w104_G0 ^ 74 = gw w104_G0_p74 := by
  exact pow_step (a := 37) (b := 37) G0_37 G0_37 P31

theorem G0_75 : gw w104_G0 ^ 75 = gw w104_G0_p75 := by
  exact pow_step (a := 74) (b := 1) G0_74 G0_1 P32

theorem G0_11 : gw w104_G0 ^ 11 = gw w104_G0_p11 := by
  exact pow_step (a := 10) (b := 1) G0_10 G0_1 P33

theorem G0_22 : gw w104_G0 ^ 22 = gw w104_G0_p22 := by
  exact pow_step (a := 11) (b := 11) G0_11 G0_11 P34

theorem G0_44 : gw w104_G0 ^ 44 = gw w104_G0_p44 := by
  exact pow_step (a := 22) (b := 22) G0_22 G0_22 P35

theorem G0_45 : gw w104_G0 ^ 45 = gw w104_G0_p45 := by
  exact pow_step (a := 44) (b := 1) G0_44 G0_1 P36

theorem G0_90 : gw w104_G0 ^ 90 = gw w104_G0_p90 := by
  exact pow_step (a := 45) (b := 45) G0_45 G0_45 P37

theorem G0_91 : gw w104_G0 ^ 91 = gw w104_G0_p91 := by
  exact pow_step (a := 90) (b := 1) G0_90 G0_1 P38

theorem G0_104 : gw w104_G0 ^ 104 = gw w104_G0_p104 := by
  exact pow_step (a := 52) (b := 52) G0_52 G0_52 P39

theorem hG0 : gw w104_G0 ^ 104 = 1 := by
  rw [G0_104]; exact gw_nil

theorem hCs : gw w104_Cs * gw w104_G0 ^ 52 * (gw w104_Cs)⁻¹ = tGmat := by
  have h : gw w104_Cs * gw w104_G0_p52 = gw tStarW * gw w104_Cs := eq22 (a:=w104_Cs) (b:=w104_G0_p52) (c:=tStarW) (d:=w104_Cs) P40
  rw [gw_tStarW, ← G0_52] at h
  exact conj_of_comm h

theorem hG08 : gw w104_G0 ^ 8 ≠ 1 := by
  rw [G0_8]
  exact gw_ne_one_of_wl P41

theorem hN35 : gw w104_N35 * gw w104_G0 * (gw w104_N35)⁻¹ = gw w104_G0 ^ 35 := by
  refine conj_of_comm ?_
  rw [G0_35]
  exact eq22 (a:=w104_N35) (b:=w104_G0) (c:=w104_G0_p35) (d:=w104_N35) P42

theorem hN75 : gw w104_N75 * gw w104_G0 * (gw w104_N75)⁻¹ = gw w104_G0 ^ 75 := by
  refine conj_of_comm ?_
  rw [G0_75]
  exact eq22 (a:=w104_N75) (b:=w104_G0) (c:=w104_G0_p75) (d:=w104_N75) P43

theorem hN63 : gw w104_N63 * gw w104_G0 * (gw w104_N63)⁻¹ = gw w104_G0 ^ 63 := by
  refine conj_of_comm ?_
  rw [G0_63]
  exact eq22 (a:=w104_N63) (b:=w104_G0) (c:=w104_G0_p63) (d:=w104_N63) P44

theorem W_1 : gw w104_W ^ 1 = gw w104_W := by
  rw [pow_one]

theorem W_2 : gw w104_W ^ 2 = gw w104_W_p2 := by
  exact pow_step (a := 1) (b := 1) W_1 W_1 P45

theorem hW : gw w104_W ^ 2 = 1 := by
  rw [W_2]; exact gw_nil

set_option maxRecDepth 100000 in
theorem hWx : gw w104_W * gw w104_G0 ^ 65 * (gw w104_W)⁻¹ = gw w104_G0 ^ 195 := by
  have e : gw w104_G0 ^ 195 = gw w104_G0 ^ 91 := pow_reduce hG0
  rw [e]
  refine conj_of_comm ?_
  rw [G0_65, G0_91]
  exact eq22 (a:=w104_W) (b:=w104_G0_p65) (c:=w104_G0_p91) (d:=w104_W) P46

theorem hWy : gw w104_W * gw w104_G0 ^ 40 = gw w104_G0 ^ 40 * gw w104_W := by
  rw [G0_40]
  exact eq22 (a:=w104_W) (b:=w104_G0_p40) (c:=w104_G0_p40) (d:=w104_W) P47

theorem E3_1 : gw w104_E3 ^ 1 = gw w104_E3 := by
  rw [pow_one]

theorem E3_2 : gw w104_E3 ^ 2 = gw w104_E3_p2 := by
  exact pow_step (a := 1) (b := 1) E3_1 E3_1 P48

theorem E3_3 : gw w104_E3 ^ 3 = gw w104_E3_p3 := by
  exact pow_step (a := 2) (b := 1) E3_2 E3_1 P49

theorem hE : gw w104_E3 ^ 3 = 1 := by
  rw [E3_3]; exact gw_nil

theorem hE1 : gw w104_E3 ≠ 1 := by
  exact gw_ne_one_of_wl P50

theorem hEs : gw w104_E3 * gw w104_G0 ^ 52 = gw w104_G0 ^ 52 * gw w104_E3 := by
  rw [G0_52]
  exact eq22 (a:=w104_E3) (b:=w104_G0_p52) (c:=w104_G0_p52) (d:=w104_E3) P51

theorem hEy : gw w104_E3 * gw w104_G0 ^ 40 = gw w104_G0 ^ 40 * gw w104_E3 := by
  rw [G0_40]
  exact eq22 (a:=w104_E3) (b:=w104_G0_p40) (c:=w104_G0_p40) (d:=w104_E3) P52

theorem inv_X : gw w104_Xi = (gw w104_X)⁻¹ := by
  exact gw_inv_of_wl P53

theorem inv_Yc : gw w104_Yci = (gw w104_Yc)⁻¹ := by
  exact gw_inv_of_wl P54

theorem comm_G : ⁅gw w104_X, gw w104_Yc⁆ = gw w104_G := by
  rw [commutatorElement_def, ← inv_X, ← inv_Yc]
  exact eq4 (a:=w104_X) (b:=w104_Yc) (c:=w104_Xi) (d:=w104_Yci) (e:=w104_G) P55

theorem mem_G : gw w104_G ∈ commutatorSet Gmat := by
  exact ⟨_, _, comm_G⟩

theorem G_1 : gw w104_G ^ 1 = gw w104_G := by
  rw [pow_one]

theorem G_2 : gw w104_G ^ 2 = gw w104_G_p2 := by
  exact pow_step (a := 1) (b := 1) G_1 G_1 P56

theorem G_4 : gw w104_G ^ 4 = gw w104_G_p4 := by
  exact pow_step (a := 2) (b := 2) G_2 G_2 P57

theorem G_8 : gw w104_G ^ 8 = gw w104_G_p8 := by
  exact pow_step (a := 4) (b := 4) G_4 G_4 P58

theorem G_3 : gw w104_G ^ 3 = gw w104_G_p3 := by
  exact pow_step (a := 2) (b := 1) G_2 G_1 P59

theorem G_6 : gw w104_G ^ 6 = gw w104_G_p6 := by
  exact pow_step (a := 3) (b := 3) G_3 G_3 P60

theorem G_12 : gw w104_G ^ 12 = gw w104_G_p12 := by
  exact pow_step (a := 6) (b := 6) G_6 G_6 P61

theorem G_13 : gw w104_G ^ 13 = gw w104_G_p13 := by
  exact pow_step (a := 12) (b := 1) G_12 G_1 P62

theorem G_26 : gw w104_G ^ 26 = gw w104_G_p26 := by
  exact pow_step (a := 13) (b := 13) G_13 G_13 P63

theorem G_52 : gw w104_G ^ 52 = gw w104_G_p52 := by
  exact pow_step (a := 26) (b := 26) G_26 G_26 P64

theorem G_104 : gw w104_G ^ 104 = gw w104_G_p104 := by
  exact pow_step (a := 52) (b := 52) G_52 G_52 P65

end CFSG.LeanEval.Ore.M.NonReal.I104
