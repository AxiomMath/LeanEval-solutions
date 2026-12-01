module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.GF4
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# E6(4): the concrete source `S` over `GF4`

`S` = companion matrix of `x⁶ + α² x³ + 1` (`α = ω`, `α² = ω²`), cyclic semisimple of order 15, and the
reality element `Z ∈ SL₆(4)` with `Z S Z⁻¹ = S⁻¹`... all as `decide +kernel` facts over the table field `GF4`.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

open Matrix

/-- the source matrix, generically in `α` -/
@[expose] def e6S {K : Type*} [Field K] (α : K) : Matrix (Fin 6) (Fin 6) K :=
  Matrix.of fun i j =>
    if (i : ℕ) = (j : ℕ) + 1 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) = 5 then 1
    else if (i : ℕ) = 3 ∧ (j : ℕ) = 5 then α ^ 2 else 0

open GF4 in
/-- the reality element -/
@[expose] def e6Zgf4 : Matrix (Fin 6) (Fin 6) GF4 :=
  !![z, z, z, z, o, z; z, z, z, o, z, z; z, z, o, z, z, v; z, o, z, z, z, z; o, z, z, z, z, z;
    z, z, z, z, z, o]

theorem det_e6S_gf4 : (e6S GF4.w).det = 1 := by decide +kernel

theorem det_e6Z_gf4 : e6Zgf4.det = 1 := by decide +kernel

theorem e6Z_eq_gf4 : e6Zgf4 = e6S GF4.w * e6Zgf4 * e6S GF4.w := by decide +kernel

end CFSG.LeanEval.Ore.ExcResidue
