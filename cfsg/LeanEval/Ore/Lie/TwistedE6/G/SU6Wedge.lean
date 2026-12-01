module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# `Λ²` of a `6 × 6` matrix in the sorted basis `e_i ∧ e_j` (`i < j`), `su6` embedding

`wedgeM g` is the `15 × 15` matrix of `2 × 2` minors; multiplicativity is 2×2 Cauchy–Binet.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

variable {k : Type*} [CommRing k]

/-- the sorted pairs `i < j` of `Fin 6`, lexicographically -/
@[expose] def wpair : Fin 15 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5),
    (3, 4), (3, 5), (4, 5)]

/-- `Λ² g` in the sorted pair basis (row = image pair, column = source pair) -/
@[expose] def wedgeM (g : Matrix (Fin 6) (Fin 6) k) : Matrix (Fin 15) (Fin 15) k :=
  Matrix.of fun a b => g (wpair a).1 (wpair b).1 * g (wpair a).2 (wpair b).2 -
    g (wpair a).1 (wpair b).2 * g (wpair a).2 (wpair b).1

theorem wedgeM_one : wedgeM (1 : Matrix (Fin 6) (Fin 6) k) = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [wedgeM, wpair, Matrix.one_apply]

set_option maxRecDepth 100000 in
/-- 2×2 Cauchy–Binet with symbolic indices -/
theorem cauchy_binet2 (g h : Matrix (Fin 6) (Fin 6) k) (a b i j : Fin 6) :
    (g * h) a i * (g * h) b j - (g * h) a j * (g * h) b i =
      ∑ n : Fin 15, (g a (wpair n).1 * g b (wpair n).2 - g a (wpair n).2 * g b (wpair n).1) *
        (h (wpair n).1 i * h (wpair n).2 j - h (wpair n).1 j * h (wpair n).2 i) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, wpair]
  simp
  ring

theorem wedgeM_mul (g h : Matrix (Fin 6) (Fin 6) k) : wedgeM (g * h) = wedgeM g * wedgeM h := by
  ext a b
  simp only [wedgeM, Matrix.of_apply, Matrix.mul_apply]
  exact cauchy_binet2 g h _ _ _ _

end CFSG.LeanEval.Ore.TwistedE6Core
