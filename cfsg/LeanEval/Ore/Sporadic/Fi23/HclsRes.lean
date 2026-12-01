module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.HclsOrDef
public import LeanEval.Ore.Sporadic.Fi23.KH.O11

/-! Residual hcls obligations (classes whose certificates have not landed): named `sorry`s. -/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

/-- The class-scan certificate `HclsOr` holds for class `11` of the class data `A`. -/
theorem hcls_res_11 : Asm.HclsOr Asm.A (11 : Fin 97) := by
  exact Or.inr cent_orb11

end CFSG.LeanEval.Ore.Fi23S
