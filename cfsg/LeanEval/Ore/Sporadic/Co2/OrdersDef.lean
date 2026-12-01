module

public import LeanEval.Ore.Sporadic.Co2.OrderLemma
public import LeanEval.Ore.Sporadic.Co2.ExportDefs

/-! # Order certificate for Conway group Co₂, definitions

`OrderOK i` states that the `i`-th representative word of `co2RepWord` has exact order `co2RepOrder i`
(checked by `decide +kernel` one index at a time in `OrdersP0`…`OrdersP11`; assembled in `Orders`). -/

public section

namespace CFSG.LeanEval.Ore.Co2M

/-- The order certificate for the `i`-th class representative of Co₂. -/
@[expose] def OrderOK (i : Fin 60) : Prop :=
  0 < co2RepOrder i ∧
    eqD DD (powL DD (evalWL DD (co2RepWord i)) (co2RepOrder i)) (idL DD) = true ∧
    ∀ p ∈ (co2RepOrder i).primeFactors,
      eqD DD (powL DD (evalWL DD (co2RepWord i)) (co2RepOrder i / p)) (idL DD) = false

instance : DecidablePred OrderOK := fun i => by unfold OrderOK; infer_instance

end CFSG.LeanEval.Ore.Co2M
