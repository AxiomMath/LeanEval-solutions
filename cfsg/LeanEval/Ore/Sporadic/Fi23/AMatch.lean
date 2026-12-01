module

public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.ClassData

/-!
# Fi23 assembly: kernel checks on the orbit lists

`sumOK`: the class-sum bound; `sigma_*`: the matching of the 97 classes with the ATLAS centraliser list.
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open CFSG.LeanEval.Ore.CertKitBig

/-- The class-sum inequality `SumOK A` holds for the concrete class data `A`: the class sizes add up to at least the group order. -/
theorem sumOK : SumOK A := by
  unfold SumOK
  decide +kernel

/-- The assignment `sigma` of ATLAS centraliser indices to the certified classes is injective. -/
theorem sigma_inj : Function.Injective sigma := by decide +kernel

/-- No certified class is assigned to the identity index `0` of the ATLAS centraliser list. -/
theorem sigma_ne : ∀ k, sigma k ≠ 0 := by decide +kernel

/-- For every certified class `k`, the centraliser-order product computed from the class data `A k` equals the ATLAS centraliser order at index `sigma k`. -/
theorem sigma_match : ∀ k, Nprod (A k) 0 6 = atlasCent.getD (sigma k) 1 := by decide +kernel

/-- The first ATLAS centraliser order (that of the identity) is the order of Fi23, `4089470473293004800`. -/
theorem atlas_id : atlasCent.getD 0 1 = 4089470473293004800 := by decide +kernel

end CFSG.LeanEval.Ore.Fi23S.Asm
