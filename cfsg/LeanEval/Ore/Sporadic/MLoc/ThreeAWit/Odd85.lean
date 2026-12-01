module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.OddCoset

/-!
# Lift data for the Fi24′ class `85` (odd centraliser order, `3 ∣ o`)

`rep 85 ^ (o/3)` is in class `4` (`pow3L`), whose lifts are cube-trivial (`base3`): `oddData_of_pow3`.
-/

public section

namespace CFSG.LeanEval.Ore.M

/-- Lift data for the class `Fi24D.rep 85`. -/
theorem oddData_85 : OddData 85 :=
  oddData_of_pow3 (85, 4) (by simp [pow3L])

end CFSG.LeanEval.Ore.M
