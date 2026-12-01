module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Id0

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Id

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

theorem q0_4 : gw c5_q0 ^ 4 = gw c5_q0_p4 := by
  exact pow_step (a := 2) (b := 2) q0_2 q0_2 P58

theorem q1_1 : gw c5_q1 ^ 1 = gw c5_q1 := by
  rw [pow_one]

theorem q1_2 : gw c5_q1 ^ 2 = gw c5_q1_p2 := by
  exact pow_step (a := 1) (b := 1) q1_1 q1_1 P59

theorem q1_3 : gw c5_q1 ^ 3 = gw c5_q1_p3 := by
  exact pow_step (a := 2) (b := 1) q1_2 q1_1 P60

theorem cq_vp_1_m1 : gw c5_q0_p4 * gw c5_q1_p3 = gw c5_cq_vp_1_acc1 := by
  exact eq2 P61

theorem cq_vp_1_m2 : gw c5_cq_vp_1_acc1 * gw c5_q2_p2 = gw c5_cq_vp_1_acc2 := by
  exact eq2 P62

theorem cq_vp_1_m3 : gw c5_cq_vp_1_acc2 * gw c5_q5 = gw c5_cq_vp_1 := by
  exact eq2 P63

theorem cq_vp_1_eq : gw c5_cq_vp_1 = gw c5_q0 ^ 4 * gw c5_q1 ^ 3 * gw c5_q2 ^ 2 * gw c5_q5 := by
  rw [q0_4, q1_3, q2_2]
  rw [cq_vp_1_m1, cq_vp_1_m2, cq_vp_1_m3]

theorem cq_vp_1_comm : gw c5_cq_vp_1 * gw c5_vp = gw c5_vp * gw c5_cq_vp_1 := by
  exact eq22 (a:=c5_cq_vp_1) (b:=c5_vp) (c:=c5_vp) (d:=c5_cq_vp_1) P64

theorem cq_vpp_0_m1 : gw c5_q0_p2 * gw c5_q1_p2 = gw c5_cq_vpp_0_acc1 := by
  exact eq2 P65

theorem cq_vpp_0_m2 : gw c5_cq_vpp_0_acc1 * gw c5_q2 = gw c5_cq_vpp_0 := by
  exact eq2 P66

theorem cq_vpp_0_eq : gw c5_cq_vpp_0 = gw c5_q0 ^ 2 * gw c5_q1 ^ 2 * gw c5_q2 := by
  rw [q0_2, q1_2]
  rw [cq_vpp_0_m1, cq_vpp_0_m2]

theorem cq_vpp_0_comm : gw c5_cq_vpp_0 * gw c5_vpp = gw c5_vpp * gw c5_cq_vpp_0 := by
  exact eq22 (a:=c5_cq_vpp_0) (b:=c5_vpp) (c:=c5_vpp) (d:=c5_cq_vpp_0) P67

theorem cq_vpp_1_m1 : gw c5_q0 * gw c5_q1_p3 = gw c5_cq_vpp_1_acc1 := by
  exact eq2 P68

theorem cq_vpp_1_m2 : gw c5_cq_vpp_1_acc1 * gw c5_q3 = gw c5_cq_vpp_1 := by
  exact eq2 P69

theorem cq_vpp_1_eq : gw c5_cq_vpp_1 = gw c5_q0 * gw c5_q1 ^ 3 * gw c5_q3 := by
  rw [q1_3]
  rw [cq_vpp_1_m1, cq_vpp_1_m2]

theorem cq_vpp_1_comm : gw c5_cq_vpp_1 * gw c5_vpp = gw c5_vpp * gw c5_cq_vpp_1 := by
  exact eq22 (a:=c5_cq_vpp_1) (b:=c5_vpp) (c:=c5_vpp) (d:=c5_cq_vpp_1) P70

theorem cq_vpp_2_m1 : gw c5_q0 * gw c5_q4 = gw c5_cq_vpp_2 := by
  exact eq2 P71

theorem cq_vpp_2_eq : gw c5_cq_vpp_2 = gw c5_q0 * gw c5_q4 := by
  rw [cq_vpp_2_m1]

theorem cq_vpp_2_comm : gw c5_cq_vpp_2 * gw c5_vpp = gw c5_vpp * gw c5_cq_vpp_2 := by
  exact eq22 (a:=c5_cq_vpp_2) (b:=c5_vpp) (c:=c5_vpp) (d:=c5_cq_vpp_2) P72

theorem cq_vpp_3_m1 : gw c5_q0_p4 * gw c5_q1 = gw c5_cq_vpp_3_acc1 := by
  exact eq2 P73

theorem cq_vpp_3_m2 : gw c5_cq_vpp_3_acc1 * gw c5_q5 = gw c5_cq_vpp_3 := by
  exact eq2 P74

theorem cq_vpp_3_eq : gw c5_cq_vpp_3 = gw c5_q0 ^ 4 * gw c5_q1 * gw c5_q5 := by
  rw [q0_4]
  rw [cq_vpp_3_m1, cq_vpp_3_m2]

theorem cq_vpp_3_comm : gw c5_cq_vpp_3 * gw c5_vpp = gw c5_vpp * gw c5_cq_vpp_3 := by
  exact eq22 (a:=c5_cq_vpp_3) (b:=c5_vpp) (c:=c5_vpp) (d:=c5_cq_vpp_3) P75

end CFSG.LeanEval.Ore.M.C5B.Id
