module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.OddCoset

/-!
# Lift data for the Fi24′ class `98` (odd centraliser order, `3 ∣ o`)

`rep 98 ^ (o/3)` is in class `3` (`pow3L`), whose lifts are cube-trivial (`base3`): `oddData_of_pow3`.
-/

public section

namespace CFSG.LeanEval.Ore.M

/-- Lift data for the class `Fi24D.rep 98`. -/
theorem oddData_98 : OddData 98 :=
  oddData_of_pow3 (98, 3) (by simp [pow3L])

end CFSG.LeanEval.Ore.M
