module

public import LeanEval.Ore.Sporadic.B5B.Defs
public import LeanEval.Ore.Sporadic.B5B.CardC
public import LeanEval.Ore.Sporadic.MLoc.C5B.InstanceFinal
public import LeanEval.Ore.Sporadic.MLoc.L5B.FiveLift5B

/-!
# B5B: `FiveLift` and `47 ∤ |C_B(zFive)|` unconditionally
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.B5B

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal CFSG.Monster.Tri
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.Blueprint CFSG.Monster.B CFSG.LeanEval.Ore.BM
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMFive
open CFSG.LeanEval.Ore.M.C5B CFSG.LeanEval.Ore.M.C5B.Gmat CFSG.LeanEval.Ore.M.L5B
open CFSG.Monster.B.Pinned (zFive)

/-- `gz` is conjugate to `xFiveB`. -/
theorem isConj_gz_xFiveB : IsConj gz xFiveB := by
  haveI : Finite Gmat := finite_Gmat'
  have ht5 : CFSG.LeanEval.Ore.M.Is5A CFSG.LeanEval.Ore.M.t5A :=
    CFSG.LeanEval.Ore.M.pick_spec CFSG.LeanEval.Ore.M.M_ex5A_proof
  have hfiveA : ∀ y : Gmat, orderOf y = 5 → InvertedByTwoA y →
      IsConj CFSG.LeanEval.Ore.M.t5A y := fun y hy hI =>
    CFSG.LeanEval.Ore.M.L5B.fiveA_conj ht5.1 hy ht5.2 hI
  obtain ⟨k, hk⟩ := isConj_xFiveB_pow_of_card CFSG.LeanEval.Ore.M.t5A hfiveA
    CFSG.LeanEval.Ore.M.L5B.h5class_holds instData.x5a instData.y11 instData.hx5a instData.hI
    instData.hy11 instData.hcomm gz hz5_gz card_centralizer_gz
  have hk5 : ¬ 5 ∣ k := by
    intro hd
    obtain ⟨j, rfl⟩ := hd
    have h1 : xFiveB ^ (5 * j) = 1 := by
      rw [pow_mul, ← orderOf_xFiveB, pow_orderOf_eq_one, one_pow]
    rw [h1] at hk
    have h1' := isConj_one_left.1 hk.symm
    have hz5 := hz5_gz
    rw [h1', orderOf_one] at hz5
    exact absurd hz5 (by decide)
  exact ((xFiveB_conj_pow hk5).trans hk).symm

/-- `FiveLift` holds unconditionally. -/
theorem fiveLift_holds : FiveLift :=
  fiveLift_of_conj xFiveB isConj_gz_xFiveB fun y hy h5 hB => five_lift_conj y hy h5 hB

/-- `47 ∤ |C_B(zFive)|`. -/
theorem not_dvd_47_card_C_B_zFive :
    ¬ 47 ∣ Nat.card (Subgroup.centralizer ({zFive} : Set NativeSporadic.B)) := by
  haveI : Finite Gmat := finite_Gmat'
  exact not_dvd_card_C_B_zFive fiveLift_holds card_centralizer_gz (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.M.C5B.B5B
