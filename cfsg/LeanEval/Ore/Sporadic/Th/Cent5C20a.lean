module

public import LeanEval.Ore.Sporadic.Th.Cent5
import CFSG.Certificates.Kernel.Common.SliceRange
import CFSG.Certificates.Kernel.Common.ForallTree

public section

namespace CFSG.LeanEval.Ore.Th5

open CFSG.Sporadic.Th CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList

/-- Indices `i < 3000` such that `el5 i` commutes with `c5 * el5 227`. -/
@[expose] def S20a : List ℕ := [0, 3, 4, 11, 14, 33, 40, 87, 106, 107, 174, 227, 266, 267, 268, 404, 513, 593, 594, 610]

@[expose] noncomputable def chk20a (k : ℕ) : Bool := chkR 227 S20a k

#kc_slice_range CFSG.LeanEval.Ore.Th5.chk20a chk20a_ 0 60

#kc_forall_tree chk20a_all (fun k => CFSG.LeanEval.Ore.Th5.chk20a k = true) 60
  CFSG.LeanEval.Ore.Th5.chk20a_

theorem pow20a : powOK 227 16 = true := by decide +kernel

theorem len20a : S20a.length = 20 := by decide +kernel

/-- Th, class 20a: `c5 * el5 227` has centraliser of order at most 20. -/
theorem Th_cent_20a :
    Nat.card (Subgroup.centralizer ({c5 * el5 227} : Set J)) ≤ 20 := by
  have h := card_centralizer_rep_le 227 16 (by norm_num) (by norm_num) pow20a S20a
    chk20a_all
  rwa [len20a] at h

end CFSG.LeanEval.Ore.Th5
