module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.OddCoset

/-!
# Lift data for the Fi24′ class `105` (odd centraliser order, `3 ∣ o`)

`rep 105 ^ (o/3)` is in class `4` (`pow3L`), whose lifts are cube-trivial (`base3`): `oddData_of_pow3`.
-/

public section

namespace CFSG.LeanEval.Ore.M

/-- Lift data for the class `Fi24D.rep 105`. -/
theorem oddData_105 : OddData 105 :=
  oddData_of_pow3 (105, 4) (by simp [pow3L])

end CFSG.LeanEval.Ore.M
