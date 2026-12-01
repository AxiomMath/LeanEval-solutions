module

public import LeanEval.Ore.Sporadic.Th.Cent5
import CFSG.Certificates.Kernel.Common.SliceRange
import CFSG.Certificates.Kernel.Common.ForallTree

public section

namespace CFSG.LeanEval.Ore.Th5

open CFSG.Sporadic.Th CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList

/-- Indices `i < 3000` such that `el5 i` commutes with `c5 * el5 268`. -/
@[expose] def S10a : List ℕ := [0, 3, 4, 11, 14, 33, 40, 87, 106, 107, 174, 227, 266, 267, 268, 282, 289, 374, 376, 390, 395, 404, 410, 412, 513, 593, 594, 602, 604, 610, 617, 619, 620, 636, 637, 803, 804, 807, 808, 833, 835, 836, 847, 848, 872, 873, 876, 877, 891, 895, 960, 962, 975, 979, 991, 993, 1071, 1077, 1140, 1142, 1146, 1148, 1153, 1155, 1235, 1237, 1265, 1301, 1444, 1457, 1468, 1472, 1537, 1546, 1548, 1552, 1555, 1579, 1597, 1599, 1620, 1656, 1662, 1673, 1680, 1681, 1686, 1787, 1788, 1790, 1791, 1812, 1820, 1821, 1842, 1844, 1958, 2055, 2060, 2063, 2145, 2243, 2244, 2249, 2261, 2361, 2364, 2378, 2402, 2403, 2406, 2408, 2415, 2419, 2526, 2626, 2666, 2673, 2733, 2819]

@[expose] noncomputable def chk10a (k : ℕ) : Bool := chkR 268 S10a k

#kc_slice_range CFSG.LeanEval.Ore.Th5.chk10a chk10a_ 0 60

#kc_forall_tree chk10a_all (fun k => CFSG.LeanEval.Ore.Th5.chk10a k = true) 60
  CFSG.LeanEval.Ore.Th5.chk10a_

theorem pow10a : powOK 268 6 = true := by decide +kernel

theorem len10a : S10a.length = 120 := by decide +kernel

/-- Th, class 10a: `c5 * el5 268` has centraliser of order at most 120. -/
theorem Th_cent_10a :
    Nat.card (Subgroup.centralizer ({c5 * el5 268} : Set J)) ≤ 120 := by
  have h := card_centralizer_rep_le 268 6 (by norm_num) (by norm_num) pow10a S10a
    chk10a_all
  rwa [len10a] at h

end CFSG.LeanEval.Ore.Th5
