module

public import LeanEval.Ore.Sporadic.J4.Wit.Tz

public section

namespace CFSG.LeanEval.Ore.J4Wit

open scoped commutatorElement
open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT2A

theorem el5_append' (w w' : List Int) : el5 (w ++ w') = el5 w * el5 w' := wordProd_append gen5 w w'

/-- **`t·z0` is a commutator in `J4`**: `t = el5 tzTWord` (the 3A element `cE = gE12 gE13 gE12⁻¹ gE13⁻¹`) and
`z0 = el5 tzZWord` (`η_1131`, the central involution of `C(cE) = 6.M22`). -/
theorem tz_commutator : ∃ x y : J, ⁅x, y⁆ = el5 tzTWord * el5 tzZWord := by
  refine ⟨(eltAt TzWords TzOps TzX)⁻¹, (eltAt TzWords TzOps TzY)⁻¹, ?_⟩
  rw [← el5_append', ← tz_elt]
  exact tz_comm_reg

end CFSG.LeanEval.Ore.J4Wit
