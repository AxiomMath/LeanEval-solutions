module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.CommLift
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd93B

/-!
# Lift data for the Fi24′ class `93` (`35a`, order 35, odd centraliser)

Rooted form (`3 ∤ 35`): for `a = 1, 2` a commutator `(x * z * x⁻¹ * z⁻¹)` of two short Y442 words lying over the class,
with `(yMc (x * z * x⁻¹ * z⁻¹))^35 = ζ^a` (CTblLib: all three lifts of `35a` to `3.Fi24′` are commutators there).
J side: a conjugator certificate (`J3A.conj_of_wordEq` / `Fi24D` word machinery); Monster side: a KDense
word-identity chain (`tools/m3a_lift`, `MWord/Dih*` style).
-/

public section

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA

/-- Commutator lifts of `rep 93` with `35`-th power `ζ` and `ζ²`. -/
theorem comm_93 : ∀ a : ℕ, (a = 1 ∨ a = 2) → ∃ x z : ↥(commutator (YGroup 4 4 2)),
    IsConj (Fi24D.rep 93) (yJ (x * z * x⁻¹ * z⁻¹)) ∧
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (x * z * x⁻¹ * z⁻¹) ^ 35 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ a := by
  intro a ha
  rcases ha with rfl | rfl
  · exact comm_93_one
  · exact comm_93_two

/-- Lift data for the class `Fi24D.rep 93`. -/
theorem oddData_93 : OddData 93 :=
  oddData_of_comm 93 35 (by decide) comm_93

end CFSG.LeanEval.Ore.M
