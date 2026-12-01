module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div

/-!
# Rational canonical form (statement)

Every square matrix over a field is similar to a block-diagonal matrix of companion matrices of
prime powers `(p i)^(e i)` of monic irreducibles.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

open Polynomial Matrix

/-- Companion matrix of `f` (size `natDegree f`): ones on the subdiagonal, last column `-coeff f i`. -/
@[expose] def compMat {K : Type*} [Field K] (f : K[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
  Matrix.of fun i j =>
    (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) + (if (j : ℕ) + 1 = f.natDegree then -f.coeff i else 0)

end CFSG.LeanEval.Ore.ExcResidue
