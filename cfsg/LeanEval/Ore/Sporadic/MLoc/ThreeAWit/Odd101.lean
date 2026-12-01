module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.OddCoset

/-!
# Lift data for the Fi24′ class `101` (odd centraliser order, `3 ∣ o`)

`rep 101 ^ (o/3)` is in class `7` (`pow3L`), whose lifts are cube-trivial (`base3`): `oddData_of_pow3`.
-/

public section

namespace CFSG.LeanEval.Ore.M

/-- Lift data for the class `Fi24D.rep 101`. -/
theorem oddData_101 : OddData 101 :=
  oddData_of_pow3 (101, 7) (by simp [pow3L])

end CFSG.LeanEval.Ore.M
