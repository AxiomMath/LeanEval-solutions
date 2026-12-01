module

public import CFSG.Blueprint.NativeSporadic
public import LeanEval.Ore.Basic
public import LeanEval.Ore.Sporadic.ONanD.Assembly

public section

namespace CFSG.LeanEval.Ore.ONanD

set_option maxRecDepth 20000

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.ON in
/-- transfer from the model `J` to the native carrier `ON` -/
theorem commutatorSet_ON : commutatorSet ON = Set.univ := by
  have h := commutatorSet_J
  have e : ON ≃* ↥J := onEquivJ
  exact commutatorSet_eq_univ_of_mulEquiv (G := ON) (H := ↥J) e h

end CFSG.LeanEval.Ore.ONanD
