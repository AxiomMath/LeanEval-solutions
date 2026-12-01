module

public import LeanEval.Ore.Sporadic.B.P3A.TreeBase
public import LeanEval.Ore.Sporadic.B.Primes.Comm

/-!
# Commutator witness from a matrix identity (abstract in the group elements)
-/

public section

namespace CFSG.LeanEval.Ore.P3AG

open CFSG.KC.BM CFSG.Monster.B CFSG.Monster.B.Pinned

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000

/-- `s * q` is a commutator if `a w = s q (w a)` in the matrix representation. -/
theorem wit_aux {a w s q : CFSG.Blueprint.NativeSporadic.B}
    (h : bMat a * bMat w = bMat s * bMat q * (bMat w * bMat a)) :
    ∃ x y : CFSG.Blueprint.NativeSporadic.B, ⁅x, y⁆ = s * q :=
  mem_commutatorSet_of_mul_eq (a := a) (b := w) (w := s * q)
    (bMat_injective (by simp only [map_mul]; exact h))

end CFSG.LeanEval.Ore.P3AG
