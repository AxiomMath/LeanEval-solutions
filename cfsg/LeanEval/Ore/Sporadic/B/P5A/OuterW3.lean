module

public import LeanEval.Ore.Sporadic.B.P5A.OuterBase
public import LeanEval.Ore.Sporadic.B.P5AW3_1.Wit
public import LeanEval.Ore.Sporadic.B.P5AW3_2.Wit
public import LeanEval.Ore.Sporadic.B.P5AW3_3.Wit

/-!
# P5A outer base witnesses for `Rk 3` (order 4)

`sFiveA * (Rk 3)^n`, `1 ≤ n < 4`, is a commutator in `B` (sorried; to be certified in the
`B/Slp31`, `B/Slp17` layout using `tools/bm`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
attribute [local instance] commutatorElement

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- `sFiveA * (Rk 3)^1` (`Rk 3` has order 4 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
TODO: record HS:2 class of `R_3^1` and its element order. -/
theorem outer_wit_3_1 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 3 ^ 1 :=
  CFSG.LeanEval.Ore.P5AW3_1.wit

/-- `sFiveA * (Rk 3)^2` (`Rk 3` has order 4 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
TODO: record HS:2 class of `R_3^2` and its element order. -/
theorem outer_wit_3_2 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 3 ^ 2 :=
  CFSG.LeanEval.Ore.P5AW3_2.wit

/-- `sFiveA * (Rk 3)^3` (`Rk 3` has order 4 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
TODO: record HS:2 class of `R_3^3` and its element order. -/
theorem outer_wit_3_3 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 3 ^ 3 :=
  CFSG.LeanEval.Ore.P5AW3_3.wit

end CFSG.LeanEval.Ore.P5A
