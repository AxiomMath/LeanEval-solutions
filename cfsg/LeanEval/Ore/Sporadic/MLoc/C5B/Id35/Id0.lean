module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Id35.IdP
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.W

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Id35

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

theorem u1_eq : gw c5_ai * gw c5_b = gw c5_u1 := by
  exact eq2 P0

theorem u2_eq : gw c5_u1 * gw c5_b = gw c5_u2 := by
  exact eq2 P1

theorem u2_1 : gw c5_u2 ^ 1 = gw c5_u2 := by
  rw [pow_one]

theorem u2_2 : gw c5_u2 ^ 2 = gw c5_u2_p2 := by
  exact pow_step (a := 1) (b := 1) u2_1 u2_1 P2

theorem u2_3 : gw c5_u2 ^ 3 = gw c5_u2_p3 := by
  exact pow_step (a := 2) (b := 1) u2_2 u2_1 P3

theorem u2_6 : gw c5_u2 ^ 6 = gw c5_u2_p6 := by
  exact pow_step (a := 3) (b := 3) u2_3 u2_3 P4

theorem u2_7 : gw c5_u2 ^ 7 = gw c5_u2_p7 := by
  exact pow_step (a := 6) (b := 1) u2_6 u2_1 P5

theorem u2_seven : gw c5_u2 ^ 7 = 1 := by
  rw [u2_7]; exact gw_nil

theorem pow7_ab2 : (gw CFSG.LeanEval.Ore.M.C5B.Gmat.aW * gw CFSG.LeanEval.Ore.M.C5B.Gmat.biW * gw CFSG.LeanEval.Ore.M.C5B.Gmat.biW) ^ 7 = 1 := by
  show (gw c5_ai * gw c5_b * gw c5_b) ^ 7 = 1
  rw [u1_eq, u2_eq]; exact u2_seven

theorem pow35_ab2 : (gw CFSG.LeanEval.Ore.M.C5B.Gmat.aW * gw CFSG.LeanEval.Ore.M.C5B.Gmat.biW * gw CFSG.LeanEval.Ore.M.C5B.Gmat.biW) ^ 35 = 1 := by
  rw [show (35 : ℕ) = 7 * 5 from rfl, pow_mul, pow7_ab2, one_pow]

end CFSG.LeanEval.Ore.M.C5B.Id35
