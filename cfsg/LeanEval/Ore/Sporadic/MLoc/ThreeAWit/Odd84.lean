module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.OddCoset

/-!
# Lift data for the Fi24′ class `84` (odd centraliser order, `3 ∣ o`)

`rep 84 ^ (o/3)` is in class `4` (`pow3L`), whose lifts are cube-trivial (`base3`): `oddData_of_pow3`.
-/

public section

namespace CFSG.LeanEval.Ore.M

/-- Lift data for the class `Fi24D.rep 84`. -/
theorem oddData_84 : OddData 84 :=
  oddData_of_pow3 (84, 4) (by simp [pow3L])

end CFSG.LeanEval.Ore.M
