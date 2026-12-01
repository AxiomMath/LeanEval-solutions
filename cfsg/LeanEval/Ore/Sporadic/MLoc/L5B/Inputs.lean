module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMFiveNoCompK

/-!
# L5B: the named residual hypotheses (statements only)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.L5B

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.HardMathSupport.Dickson.I271

/-- **H_5B_prime**: no element of order `17, 19, 23, 29, 31, 41, 47, 59, 71` commutes with a 5B-element. -/
@[expose] def H_5B_prime_stmt : Prop := ∀ z y : Gmat, IsConj xFiveB z → z * y = y * z →
    orderOf y ∈ ({17, 19, 23, 29, 31, 41, 47, 59, 71} : Finset ℕ) → False

/-- **H_5B_2C**: an element with 5B 5-part and order divisible by 4 has no 2A involution power. -/
@[expose] def H_5B_2C_stmt : Prop := ∀ g : Gmat, 5 ∣ orderOf g → 4 ∣ orderOf g →
    (∃ k, IsConj (xFiveB ^ k) (g ^ (orderOf g / 5))) → ¬ IsConj tGmat (g ^ (orderOf g / 2))

/-- **5-classification**: an element of order 5 not conjugate to `t5A` is conjugate to a power of `xFiveB`
(`M5BClass` together with the uniqueness of the class 5A). -/
@[expose] def H_5class_stmt : Prop := ∀ y : Gmat, orderOf y = 5 → ¬ IsConj t5A y →
    ∃ k, IsConj (xFiveB ^ k) y

end CFSG.LeanEval.Ore.M.L5B
