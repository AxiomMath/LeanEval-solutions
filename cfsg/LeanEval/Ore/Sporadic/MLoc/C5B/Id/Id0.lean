module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.IdP
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSeven
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.W

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Id

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

theorem gw_xW : gw xW = xGmat := by
  rw [← CFSG.HardMathSupport.Timmesfeld.SporadicBalance.tG_eq_xGmat]; exact rfl

theorem bridge_z : c5_z = CFSG.LeanEval.Ore.M.C5B.Gmat.zW := rfl

theorem bridge_a : c5_a = CFSG.LeanEval.Ore.M.C5B.Gmat.aiW := rfl

theorem bridge_ai : c5_ai = CFSG.LeanEval.Ore.M.C5B.Gmat.aW := rfl

theorem bridge_b : c5_b = CFSG.LeanEval.Ore.M.C5B.Gmat.biW := rfl

theorem bridge_bi : c5_bi = CFSG.LeanEval.Ore.M.C5B.Gmat.bW := rfl

theorem bridge_q0 : c5_q0 = CFSG.LeanEval.Ore.M.C5B.Gmat.qW0 := rfl

theorem bridge_q1 : c5_q1 = CFSG.LeanEval.Ore.M.C5B.Gmat.qW1 := rfl

theorem bridge_q2 : c5_q2 = CFSG.LeanEval.Ore.M.C5B.Gmat.qW2 := rfl

theorem bridge_q3 : c5_q3 = CFSG.LeanEval.Ore.M.C5B.Gmat.qW3 := rfl

theorem bridge_q4 : c5_q4 = CFSG.LeanEval.Ore.M.C5B.Gmat.qW4 := rfl

theorem bridge_q5 : c5_q5 = CFSG.LeanEval.Ore.M.C5B.Gmat.qW5 := rfl


theorem inv_a : gw c5_ai = (gw c5_a)⁻¹ := by
  exact gw_inv_of_wl P0

theorem inv_b : gw c5_bi = (gw c5_b)⁻¹ := by
  exact gw_inv_of_wl P1

theorem hcj : gw c5_cj * gw c5_w * (gw c5_cj)⁻¹ = gw xW := by
  refine conj_of_comm ?_
  exact eq22 (a:=c5_cj) (b:=c5_w) (c:=xW) (d:=c5_cj) P2

theorem ai2_eq : gw c5_ai * gw c5_ai = gw c5_ai2 := by
  exact eq2 P3

theorem wt_eq : gw c5_ai2 * gw c5_b = gw c5_wt := by
  exact eq2 P4

theorem wt_1 : gw c5_wt ^ 1 = gw c5_wt := by
  rw [pow_one]

theorem wt_2 : gw c5_wt ^ 2 = gw c5_wt_p2 := by
  exact pow_step (a := 1) (b := 1) wt_1 wt_1 P5

theorem wt_3 : gw c5_wt ^ 3 = gw c5_w := by
  exact pow_step (a := 2) (b := 1) wt_2 wt_1 P6

theorem b2_eq : gw c5_b * gw c5_b = gw c5_b2 := by
  exact eq2 P7

theorem g3_eq : gw c5_b2 * gw c5_a = gw c5_g3 := by
  exact eq2 P8

theorem g3_1 : gw c5_g3 ^ 1 = gw c5_g3 := by
  rw [pow_one]

theorem g3_2 : gw c5_g3 ^ 2 = gw c5_g3_p2 := by
  exact pow_step (a := 1) (b := 1) g3_1 g3_1 P9

theorem g3_3 : gw c5_g3 ^ 3 = gw c5_vpp := by
  exact pow_step (a := 2) (b := 1) g3_2 g3_1 P10

theorem vpp_1 : gw c5_vpp ^ 1 = gw c5_vpp := by
  rw [pow_one]

theorem vpp_2 : gw c5_vpp ^ 2 = gw c5_vpp_p2 := by
  exact pow_step (a := 1) (b := 1) vpp_1 vpp_1 P11

theorem vpp_sq : gw c5_vpp ^ 2 = 1 := by
  rw [vpp_2]; exact gw_nil

theorem vpp_ne : gw c5_vpp ≠ 1 := by
  exact gw_ne_one_of_wl P12

theorem v1w1_s : gw c5_b * gw c5_ai = gw c5_v1w1 := by
  exact eq2 P13

theorem v1w1_1 : gw c5_v1w1 ^ 1 = gw c5_v1w1 := by
  rw [pow_one]

theorem v1w1_2 : gw c5_v1w1 ^ 2 = gw c5_v1w1_p2 := by
  exact pow_step (a := 1) (b := 1) v1w1_1 v1w1_1 P14

theorem v1w1_4 : gw c5_v1w1 ^ 4 = gw c5_vp := by
  exact pow_step (a := 2) (b := 2) v1w1_2 v1w1_2 P15

theorem vp_1 : gw c5_vp ^ 1 = gw c5_vp := by
  rw [pow_one]

theorem vp_2 : gw c5_vp ^ 2 = gw c5_vp_p2 := by
  exact pow_step (a := 1) (b := 1) vp_1 vp_1 P16

theorem vp_sq : gw c5_vp ^ 2 = 1 := by
  rw [vp_2]; exact gw_nil

theorem vp_ne : gw c5_vp ≠ 1 := by
  exact gw_ne_one_of_wl P17

theorem v2w1_s : gw c5_ai * gw c5_b = gw c5_v2w1 := by
  exact eq2 P18

theorem v2w2_s : gw c5_bi * gw c5_v2w1 = gw c5_v2w2 := by
  exact eq2 P19

theorem v2w3_s : gw c5_bi * gw c5_v2w2 = gw c5_v2w3 := by
  exact eq2 P20

theorem v2w4_s : gw c5_a * gw c5_v2w3 = gw c5_v2w4 := by
  exact eq2 P21

theorem v2w4_1 : gw c5_v2w4 ^ 1 = gw c5_v2w4 := by
  rw [pow_one]

theorem v2w4_2 : gw c5_v2w4 ^ 2 = gw c5_v2w4_p2 := by
  exact pow_step (a := 1) (b := 1) v2w4_1 v2w4_1 P22

theorem v2w4_4 : gw c5_v2w4 ^ 4 = gw c5_v2w4_p4 := by
  exact pow_step (a := 2) (b := 2) v2w4_2 v2w4_2 P23

theorem v2w4_5 : gw c5_v2w4 ^ 5 = gw c5_v2 := by
  exact pow_step (a := 4) (b := 1) v2w4_4 v2w4_1 P24

theorem v2_1 : gw c5_v2 ^ 1 = gw c5_v2 := by
  rw [pow_one]

theorem v2_2 : gw c5_v2 ^ 2 = gw c5_v2_p2 := by
  exact pow_step (a := 1) (b := 1) v2_1 v2_1 P25

theorem v2_sq : gw c5_v2 ^ 2 = 1 := by
  rw [v2_2]; exact gw_nil

theorem v2_ne : gw c5_v2 ≠ 1 := by
  exact gw_ne_one_of_wl P26

theorem v12_eq : gw c5_vp * gw c5_v2 = gw c5_v12 := by
  exact eq2 P27

theorem v1v2_comm : gw c5_vp * gw c5_v2 = gw c5_v2 * gw c5_vp := by
  exact eq22 (a:=c5_vp) (b:=c5_v2) (c:=c5_v2) (d:=c5_vp) P28

theorem v12_1 : gw c5_v12 ^ 1 = gw c5_v12 := by
  rw [pow_one]

theorem v12_2 : gw c5_v12 ^ 2 = gw c5_v12_p2 := by
  exact pow_step (a := 1) (b := 1) v12_1 v12_1 P29

theorem v12_sq : gw c5_v12 ^ 2 = 1 := by
  rw [v12_2]; exact gw_nil

theorem v12_ne : gw c5_v12 ≠ 1 := by
  exact gw_ne_one_of_wl P30

theorem f1w1_s : gw c5_ai * gw c5_b = gw c5_f1w1 := by
  exact eq2 P31

theorem f1w2_s : gw c5_b * gw c5_f1w1 = gw c5_f1w2 := by
  exact eq2 P32

theorem f1w3_s : gw c5_b * gw c5_f1w2 = gw c5_f1w3 := by
  exact eq2 P33

theorem f1w4_s : gw c5_a * gw c5_f1w3 = gw c5_f1w4 := by
  exact eq2 P34

theorem f1w4_1 : gw c5_f1w4 ^ 1 = gw c5_f1w4 := by
  rw [pow_one]

theorem f1w4_2 : gw c5_f1w4 ^ 2 = gw c5_f1 := by
  exact pow_step (a := 1) (b := 1) f1w4_1 f1w4_1 P35

theorem f2w1_s : gw c5_bi * gw c5_a = gw c5_f2w1 := by
  exact eq2 P36

theorem f2w2_s : gw c5_a * gw c5_f2w1 = gw c5_f2w2 := by
  exact eq2 P37

theorem f2w3_s : gw c5_b * gw c5_f2w2 = gw c5_f2w3 := by
  exact eq2 P38

theorem f2w4_s : gw c5_ai * gw c5_f2w3 = gw c5_f2w4 := by
  exact eq2 P39

theorem f2w4_1 : gw c5_f2w4 ^ 1 = gw c5_f2w4 := by
  rw [pow_one]

theorem f2w4_2 : gw c5_f2w4 ^ 2 = gw c5_f2 := by
  exact pow_step (a := 1) (b := 1) f2w4_1 f2w4_1 P40

theorem f1_vp_comm : gw c5_f1 * gw c5_vp = gw c5_vp * gw c5_f1 := by
  exact eq22 (a:=c5_f1) (b:=c5_vp) (c:=c5_vp) (d:=c5_f1) P41

theorem f1_1 : gw c5_f1 ^ 1 = gw c5_f1 := by
  rw [pow_one]

theorem f1_2 : gw c5_f1 ^ 2 = gw c5_f1_p2 := by
  exact pow_step (a := 1) (b := 1) f1_1 f1_1 P42

theorem f1_4 : gw c5_f1 ^ 4 = gw c5_f1_p4 := by
  exact pow_step (a := 2) (b := 2) f1_2 f1_2 P43

theorem f1_5 : gw c5_f1 ^ 5 = gw c5_f1_p5 := by
  exact pow_step (a := 4) (b := 1) f1_4 f1_1 P44

theorem f1_five : gw c5_f1 ^ 5 = 1 := by
  rw [f1_5]; exact gw_nil

theorem f1_ne : gw c5_f1 ≠ 1 := by
  exact gw_ne_one_of_wl P45

theorem f2_vpp_comm : gw c5_f2 * gw c5_vpp = gw c5_vpp * gw c5_f2 := by
  exact eq22 (a:=c5_f2) (b:=c5_vpp) (c:=c5_vpp) (d:=c5_f2) P46

theorem f2_1 : gw c5_f2 ^ 1 = gw c5_f2 := by
  rw [pow_one]

theorem f2_2 : gw c5_f2 ^ 2 = gw c5_f2_p2 := by
  exact pow_step (a := 1) (b := 1) f2_1 f2_1 P47

theorem f2_4 : gw c5_f2 ^ 4 = gw c5_f2_p4 := by
  exact pow_step (a := 2) (b := 2) f2_2 f2_2 P48

theorem f2_5 : gw c5_f2 ^ 5 = gw c5_f2_p5 := by
  exact pow_step (a := 4) (b := 1) f2_4 f2_1 P49

theorem f2_five : gw c5_f2 ^ 5 = 1 := by
  rw [f2_5]; exact gw_nil

theorem f2_ne : gw c5_f2 ≠ 1 := by
  exact gw_ne_one_of_wl P50

theorem q0_1 : gw c5_q0 ^ 1 = gw c5_q0 := by
  rw [pow_one]

theorem q0_2 : gw c5_q0 ^ 2 = gw c5_q0_p2 := by
  exact pow_step (a := 1) (b := 1) q0_1 q0_1 P51

theorem q2_1 : gw c5_q2 ^ 1 = gw c5_q2 := by
  rw [pow_one]

theorem q2_2 : gw c5_q2 ^ 2 = gw c5_q2_p2 := by
  exact pow_step (a := 1) (b := 1) q2_1 q2_1 P52

theorem q2_3 : gw c5_q2 ^ 3 = gw c5_q2_p3 := by
  exact pow_step (a := 2) (b := 1) q2_2 q2_1 P53

theorem cq_vp_0_m1 : gw c5_q0_p2 * gw c5_q2_p3 = gw c5_cq_vp_0_acc1 := by
  exact eq2 P54

theorem cq_vp_0_m2 : gw c5_cq_vp_0_acc1 * gw c5_q3 = gw c5_cq_vp_0_acc2 := by
  exact eq2 P55

theorem cq_vp_0_m3 : gw c5_cq_vp_0_acc2 * gw c5_q4 = gw c5_cq_vp_0 := by
  exact eq2 P56

theorem cq_vp_0_eq : gw c5_cq_vp_0 = gw c5_q0 ^ 2 * gw c5_q2 ^ 3 * gw c5_q3 * gw c5_q4 := by
  rw [q0_2, q2_3]
  rw [cq_vp_0_m1, cq_vp_0_m2, cq_vp_0_m3]

theorem cq_vp_0_comm : gw c5_cq_vp_0 * gw c5_vp = gw c5_vp * gw c5_cq_vp_0 := by
  exact eq22 (a:=c5_cq_vp_0) (b:=c5_vp) (c:=c5_vp) (d:=c5_cq_vp_0) P57

end CFSG.LeanEval.Ore.M.C5B.Id
