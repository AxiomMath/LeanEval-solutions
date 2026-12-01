module

public import LeanEval.Ore.Sporadic.Local.CyclicLyFix

/-!
# Ly: an element of order 11

`t11 = word11` (the s-cyclic word, `dim Fix = 11`), `order_t11 : orderOf t11 = 11`.
-/

public section

namespace CFSG.LeanEval.Ore.Ly77

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore.Cyclic.LyFix

/-- An element of order 11 of the corpus Ly. -/
@[expose] noncomputable def t11 : J := evalWord seedFam word11

theorem order_t11 : orderOf t11 = 11 := order11

end CFSG.LeanEval.Ore.Ly77
