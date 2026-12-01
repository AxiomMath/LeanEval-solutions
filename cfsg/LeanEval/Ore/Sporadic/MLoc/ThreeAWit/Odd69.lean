module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.OddCoset

/-!
# Lift data for the Fi24′ class `69` (odd centraliser order, `3 ∣ o`)

`rep 69 ^ (o/3)` is in class `7` (`pow3L`), whose lifts are cube-trivial (`base3`): `oddData_of_pow3`.
-/

public section

namespace CFSG.LeanEval.Ore.M

/-- Lift data for the class `Fi24D.rep 69`. -/
theorem oddData_69 : OddData 69 :=
  oddData_of_pow3 (69, 7) (by simp [pow3L])

end CFSG.LeanEval.Ore.M
