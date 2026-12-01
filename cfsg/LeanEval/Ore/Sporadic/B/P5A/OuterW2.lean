module

public import LeanEval.Ore.Sporadic.B.P5A.OuterBase
public import LeanEval.Ore.Sporadic.B.P5AW2_1.Wit
public import LeanEval.Ore.Sporadic.B.P5AW2_2.Wit
public import LeanEval.Ore.Sporadic.B.P5AW2_3.Wit

/-!
# P5A outer base witnesses for `Rk 2` (order 4)

`sFiveA * (Rk 2)^n`, `1 ≤ n < 4`, is a commutator in `B` (sorried; to be certified in the
`B/Slp31`, `B/Slp17` layout using `tools/bm`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
attribute [local instance] commutatorElement

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- `sFiveA * (Rk 2)^1` (`Rk 2` has order 4 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW2_1` (invpair witness). -/
theorem outer_wit_2_1 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 2 ^ 1 :=
  CFSG.LeanEval.Ore.P5AW2_1.wit

/-- `sFiveA * (Rk 2)^2` (`Rk 2` has order 4 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW2_2` (invpair witness). -/
theorem outer_wit_2_2 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 2 ^ 2 :=
  CFSG.LeanEval.Ore.P5AW2_2.wit

/-- `sFiveA * (Rk 2)^3` (`Rk 2` has order 4 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW2_3` (invpair witness). -/
theorem outer_wit_2_3 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 2 ^ 3 :=
  CFSG.LeanEval.Ore.P5AW2_3.wit

end CFSG.LeanEval.Ore.P5A
