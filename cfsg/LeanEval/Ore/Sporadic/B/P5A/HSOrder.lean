module

public import LeanEval.Ore.Sporadic.HS.OrderNo14

/-!
# `HS` has no element of order 14 (native carrier)

Class cover of `HS` on 1100 points (`s-HS-2`) plus `repG k ^ n = 1` for a short list of exponents
`n` not a multiple of 14; transported along `nativeEquivG0`.
-/

public section

namespace CFSG.LeanEval.Ore

theorem HS_orderOf_ne_14 (x : CFSG.Blueprint.NativeSporadic.HS) : orderOf x ≠ 14 :=
  HS.HS_no_order_14 x

end CFSG.LeanEval.Ore
