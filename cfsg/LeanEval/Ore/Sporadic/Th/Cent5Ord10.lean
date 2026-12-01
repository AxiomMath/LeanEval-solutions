module

public import LeanEval.Ore.Sporadic.Th.Cent5Ord
import CFSG.Certificates.Kernel.Common.SliceRange
import CFSG.Certificates.Kernel.Common.ForallTree

/-!
# Th, classes `10a` and `20a`: the element orders of `c5 * el5 268` and `c5 * el5 227`
-/

public section

namespace CFSG.LeanEval.Ore.Th5

open CFSG.Sporadic.Th CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThFive

theorem pow_one_10a : powOne 268 10 = true := by decide +kernel
theorem pow_ne_10a_5 : powNe 268 5 = true := by decide +kernel
theorem pow_ne_10a_2 : powNe 268 2 = true := by decide +kernel

theorem Th_order_10a : orderOf (c5 * el5 268) = 10 := by
  refine orderOf_rep 268 10 (by norm_num) (by norm_num) (by norm_num) pow_one_10a ?_
  intro r hr hd
  have hle : r ≤ 10 := Nat.le_of_dvd (by norm_num) hd
  have h25 : r = 2 ∨ r = 5 := by
    interval_cases r <;> first | exact absurd hr (by decide) | exact absurd hd (by decide) | omega
  rcases h25 with rfl | rfl
  · show powNe 268 5 = true
    exact pow_ne_10a_5
  · show powNe 268 2 = true
    exact pow_ne_10a_2

theorem pow_one_20a : powOne 227 20 = true := by decide +kernel
theorem pow_ne_20a_10 : powNe 227 10 = true := by decide +kernel
theorem pow_ne_20a_4 : powNe 227 4 = true := by decide +kernel

theorem Th_order_20a : orderOf (c5 * el5 227) = 20 := by
  refine orderOf_rep 227 20 (by norm_num) (by norm_num) (by norm_num) pow_one_20a ?_
  intro r hr hd
  have hle : r ≤ 20 := Nat.le_of_dvd (by norm_num) hd
  have h25 : r = 2 ∨ r = 5 := by
    interval_cases r <;> first | exact absurd hr (by decide) | exact absurd hd (by decide) | omega
  rcases h25 with rfl | rfl
  · show powNe 227 10 = true
    exact pow_ne_20a_10
  · show powNe 227 4 = true
    exact pow_ne_20a_4

end CFSG.LeanEval.Ore.Th5
