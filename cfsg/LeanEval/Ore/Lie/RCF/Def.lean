module

public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Rational canonical form: matrices

Companion matrices (`compEntry`) and block-diagonal matrices of companion blocks (`bdEntry`,
`bdMat`), indexed by natural numbers, used to state the rational canonical form of an endomorphism.
-/

public section

namespace CFSG.LeanEval.Ore.RCF

variable {K : Type*} [Field K]

/-- companion matrix entry of x^d + c[d-1] x^(d-1) + ... + c[0], d = c.length:
    column j (j+1<d) is e_{j+1}; the last column is -c. -/
@[expose] def compEntry (c : List K) (a b : ℕ) : K :=
  if a = b + 1 then 1 else if b + 1 = c.length then -(c.getD a 0) else 0

/-- block-diagonal of companion matrices, entries by Nat indices -/
@[expose] def bdEntry : List (List K) → ℕ → ℕ → K
  | [], _, _ => 0
  | c :: L, a, b =>
      if a < c.length ∧ b < c.length then compEntry c a b
      else if c.length ≤ a ∧ c.length ≤ b then bdEntry L (a - c.length) (b - c.length)
      else 0

/-- The `n × n` block-diagonal matrix of companion matrices of the polynomials in `L`. -/
@[expose] def bdMat (L : List (List K)) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => bdEntry L a b

end CFSG.LeanEval.Ore.RCF
