module

public import LeanEval.Ore.Sporadic.HNCls.KWEqAll

/-!
# Bridge, part 7: `Bridge kW`
-/

public section

namespace CFSG.LeanEval.Ore.HNCls

open _root_.Ore.HNFix CFSG.LeanEval.Ore.HNA12

/-- **The A₁₂ bridge**: `Stab_{PH}(x₀) ≅ A₁₂` with `repA j ↦ wordPH (kW j)`. -/
theorem bridge_kW_proof : Bridge kW :=
  ⟨thetaK, fun j => by
    rw [thetaK_eq_Ej]
    exact Subtype.ext (kW_eq j).symm⟩

end CFSG.LeanEval.Ore.HNCls
