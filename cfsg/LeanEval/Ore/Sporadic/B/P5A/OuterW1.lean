module

public import LeanEval.Ore.Sporadic.B.P5A.OuterBase
public import LeanEval.Ore.Sporadic.B.P5AW1.Wit

/-!
# P5A outer base witnesses for `Rk 1` (order 2)

`sFiveA * (Rk 1)^n`, `1 ≤ n < 2`, is a commutator in `B` (sorried; to be certified in the
`B/Slp31`, `B/Slp17` layout using `tools/bm`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
attribute [local instance] commutatorElement

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- `sFiveA * (Rk 1)^1` (`Rk 1` has order 2 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW1` (invpair witness). -/
theorem outer_wit_1_1 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 1 ^ 1 :=
  CFSG.LeanEval.Ore.P5AW1.wit

end CFSG.LeanEval.Ore.P5A
