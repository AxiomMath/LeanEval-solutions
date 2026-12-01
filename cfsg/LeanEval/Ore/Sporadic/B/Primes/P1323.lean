module

public import LeanEval.Ore.Sporadic.B.Primes.P47Exact
public import LeanEval.Ore.Sporadic.B.Primes.Chain

/-!
# B-P: centraliser bounds for `p = 13, 17, 19, 23`

Packages the bounds of `Chain` as `|C_B(z)| ≤ 312, 68, 38, 46` for elements of orders `13, 17, 19, 23`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic Subgroup

/-- `|C_B(z)| ≤ 312` for `z` of order 13, from a normaliser witness `x z x⁻¹ = z ^ 2` and the Sylow-arithmetic /
pruning chain of `Chain.lean`. -/
theorem B13_card_centralizer_le (z x : B) (hz : orderOf z = 13) (hx : x * z * x⁻¹ = z ^ 2) :
    Nat.card (centralizer ({z} : Set B)) ≤ 312 :=
  B13_chain_le W17_holds z x hz hx

/-- `|C_B(z)| ≤ 68` for `z` of order 17, from a normaliser witness `x z x⁻¹ = z ^ 3` and the Sylow-arithmetic /
pruning chain of `Chain.lean`. -/
theorem B17_card_centralizer_le (z x : B) (hz : orderOf z = 17) (hx : x * z * x⁻¹ = z ^ 3) :
    Nat.card (centralizer ({z} : Set B)) ≤ 68 :=
  B17_chain_le W17_holds z x hz hx

/-- `|C_B(z)| ≤ 38` for `z` of order 19, from a normaliser witness `x z x⁻¹ = z ^ 2` and the Sylow-arithmetic /
pruning chain of `Chain.lean`. -/
theorem B19_card_centralizer_le (z x : B) (hz : orderOf z = 19) (hx : x * z * x⁻¹ = z ^ 2) :
    Nat.card (centralizer ({z} : Set B)) ≤ 38 :=
  B19_chain_le W17_holds z x hz hx

/-- `|C_B(z)| ≤ 46` for `z` of order 23, from a normaliser witness `x z x⁻¹ = z ^ 2` and the Sylow-arithmetic /
pruning chain of `Chain.lean`. -/
theorem B23_card_centralizer_le (z x : B) (hz : orderOf z = 23) (hx : x * z * x⁻¹ = z ^ 2) :
    Nat.card (centralizer ({z} : Set B)) ≤ 46 :=
  B23_chain_le W17_holds z x hz hx

end CFSG.LeanEval.Ore
