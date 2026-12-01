module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.OddCoset

/-!
# Lift data for the Fi24′ class `106` (odd centraliser order, `3 ∣ o`)

`rep 106 ^ (o/3)` is in class `4` (`pow3L`), whose lifts are cube-trivial (`base3`): `oddData_of_pow3`.
-/

public section

namespace CFSG.LeanEval.Ore.M

/-- Lift data for the class `Fi24D.rep 106`. -/
theorem oddData_106 : OddData 106 :=
  oddData_of_pow3 (106, 4) (by simp [pow3L])

end CFSG.LeanEval.Ore.M
