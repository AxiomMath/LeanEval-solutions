module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF2

/-!
# `pair_cover_data`: the hypothesis / conclusion predicates

`PairHyp A D e b3 b2` is the conjunction of the hypotheses of `pair_cover_data`
(`L3Bres9NF4.lean`), `PairConcl A D b3 b2` its conclusion.  See `BLUEPRINT-H9even.md` §7.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix

/-- hypotheses of `pair_cover_data` for the pair `(A, D)`, the exponent `e` and the cocycles
`b3` (of the `3`-part) and `b2` (of the `2`-part). -/
def PairHyp (A D : GL (Fin 12) (ZMod 3)) (e : ℕ) (b3 b2 : Fin 12 → ZMod 3) : Prop :=
  A ∈ rhoH0.range ∧ D ∈ rhoH0.range ∧ A * D = D * A ∧ A ^ 3 = 1 ∧
    Matrix.rank (((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) ^ 2) ≠ 4 ∧
    D ^ 2 ^ e = 1 ∧ (D = 1 ∨ mfix (D ^ 2 ^ (e - 1)) = 8) ∧
    b3 ᵥ* (1 + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) +
      (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2) = 0 ∧
    b2 ᵥ* ∑ i ∈ Finset.range (2 ^ e), (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ i = 0 ∧
    b3 ᵥ* (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + b2 =
      b3 + b2 ᵥ* (A : Matrix (Fin 12) (Fin 12) (ZMod 3))

/-- conclusion of `pair_cover_data`: a cover `T`, or `(A-1)² = 0` and `q(b3) = 0`. -/
def PairConcl (A D : GL (Fin 12) (ZMod 3)) (b3 b2 : Fin 12 → ZMod 3) : Prop :=
  (∃ T : GL (Fin 12) (ZMod 3), T ∈ rhoH0.range ∧ T * T = 1 ∧ T ≠ 1 ∧ mfix T ≠ 8 ∧
      T * (A * D) = (A * D) * T ∧
      ∃ v : Fin 12 → ZMod 3, v ᵥ* ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) = 0 ∧
        (b2 + b3 ᵥ* (D : Matrix (Fin 12) (Fin 12) (ZMod 3))) ᵥ*
          ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) =
        v ᵥ* (((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)) ∨
    (((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)
        = 0 ∧ cubeQ (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) b3 = 0)

end CFSG.LeanEval.Ore.M
