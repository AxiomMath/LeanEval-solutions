module

public import LeanEval.Ore.Sporadic.ONanD.Model
public import LeanEval.Ore.Sporadic.ONanD.Data

public section

namespace CFSG.LeanEval.Ore.ONanD

open CFSG.Sporadic.ON

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 20000

/-- class representatives: commutators of two words in the generators -/
@[expose] noncomputable def rep (i : Fin 30) : J := evalWord (Utab i) * evalWord (Vtab i) * (evalWord (Utab i))⁻¹ * (evalWord (Vtab i))⁻¹

theorem rep_comm (i : Fin 30) : rep i ∈ commutatorSet J := ⟨_, _, rfl⟩

end CFSG.LeanEval.Ore.ONanD
