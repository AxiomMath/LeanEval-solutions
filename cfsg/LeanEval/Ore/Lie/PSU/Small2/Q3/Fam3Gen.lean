module

public import LeanEval.Ore.Lie.PSU.Small2.Q3.FrevGen

/-!
Generic algebra for the `q = 3` families: products `x₀ x₁ (x₂^a x₃^b)`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

open Polynomial CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K]

theorem coeff0_mulq (p q : K[X]) : (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := mul_coeff_zero p q

theorem coeff0_powq (p : K[X]) (n : ℕ) : (p ^ n).coeff 0 = (p.coeff 0) ^ n := by
  simp [coeff_zero_eq_eval_zero, eval_pow]

theorem coeff0_four (x0 x1 x2 x3 : K[X]) (a b : ℕ) :
    (x0 * x1 * (x2 ^ a * x3 ^ b)).coeff 0 =
      x0.coeff 0 * x1.coeff 0 * ((x2.coeff 0) ^ a * (x3.coeff 0) ^ b) := by
  rw [coeff0_mulq, coeff0_mulq, coeff0_mulq, coeff0_powq, coeff0_powq]

theorem coeff0_four_ne {x0 x1 x2 x3 : K[X]} (a b : ℕ) (h0 : x0.coeff 0 ≠ 0) (h1 : x1.coeff 0 ≠ 0)
    (h2 : x2.coeff 0 ≠ 0) (h3 : x3.coeff 0 ≠ 0) : (x0 * x1 * (x2 ^ a * x3 ^ b)).coeff 0 ≠ 0 := by
  rw [coeff0_four]
  exact mul_ne_zero (mul_ne_zero h0 h1) (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))

theorem frev_four {x0 x1 x2 x3 : K[X]} (a b : ℕ) (h0 : x0.coeff 0 ≠ 0) (h1 : x1.coeff 0 ≠ 0)
    (h2 : x2.coeff 0 ≠ 0) (h3 : x3.coeff 0 ≠ 0) :
    frev (x0 * x1 * (x2 ^ a * x3 ^ b)) = frev x0 * frev x1 * (frev x2 ^ a * frev x3 ^ b) := by
  have h23 : (x2 ^ a * x3 ^ b).coeff 0 ≠ 0 := by
    rw [coeff0_mulq, coeff0_powq, coeff0_powq]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  rw [frev_mul _ _ (mul_ne_zero' h0 h1) h23, frev_mul _ _ h0 h1, frev_mul _ _ (by
    rw [coeff0_powq]; exact pow_ne_zero _ h2) (by rw [coeff0_powq]; exact pow_ne_zero _ h3),
    frev_pow h2, frev_pow h3]
where
  mul_ne_zero' {p q : K[X]} (hp : p.coeff 0 ≠ 0) (hq : q.coeff 0 ≠ 0) : (p * q).coeff 0 ≠ 0 := by
    rw [coeff0_mulq]; exact mul_ne_zero hp hq

theorem map_four (σ : K →+* K) (x0 x1 x2 x3 : K[X]) (a b : ℕ) :
    (x0 * x1 * (x2 ^ a * x3 ^ b)).map σ =
      x0.map σ * x1.map σ * (x2.map σ ^ a * x3.map σ ^ b) := by
  simp only [Polynomial.map_mul, Polynomial.map_pow]

theorem monic_four {x0 x1 x2 x3 : K[X]} (a b : ℕ) (h0 : x0.Monic) (h1 : x1.Monic) (h2 : x2.Monic)
    (h3 : x3.Monic) : (x0 * x1 * (x2 ^ a * x3 ^ b)).Monic :=
  (h0.mul h1).mul ((h2.pow a).mul (h3.pow b))

theorem natDegree_four {x0 x1 x2 x3 : K[X]} (a b : ℕ) (h0 : x0.Monic) (h1 : x1.Monic)
    (h2 : x2.Monic) (h3 : x3.Monic) :
    (x0 * x1 * (x2 ^ a * x3 ^ b)).natDegree =
      x0.natDegree + x1.natDegree + (a * x2.natDegree + b * x3.natDegree) := by
  rw [(h0.mul h1).natDegree_mul ((h2.pow a).mul (h3.pow b)), h0.natDegree_mul h1,
    (h2.pow a).natDegree_mul (h3.pow b), natDegree_pow, natDegree_pow]

theorem cop_four {x y : Fin 4 → K[X]} (a b : ℕ) (h : ∀ i j, IsCoprime (x i) (y j)) :
    IsCoprime (x 0 * x 1 * (x 2 ^ a * x 3 ^ b)) (y 0 * y 1 * (y 2 ^ a * y 3 ^ b)) := by
  have hr : ∀ i, IsCoprime (x i) (y 0 * y 1 * (y 2 ^ a * y 3 ^ b)) := fun i =>
    ((h i 0).mul_right (h i 1)).mul_right (((h i 2).pow_right).mul_right ((h i 3).pow_right))
  exact ((hr 0).mul_left (hr 1)).mul_left (((hr 2).pow_left).mul_left ((hr 3).pow_left))

theorem cop_split {x0 x1 z0 z1 : K[X]} (a b : ℕ) (h00 : IsCoprime x0 z0) (h01 : IsCoprime x0 z1)
    (h10 : IsCoprime x1 z0) (h11 : IsCoprime x1 z1) :
    IsCoprime (x0 * x1) (z0 ^ a * z1 ^ b) :=
  (((h00.pow_right).mul_right (h01.pow_right))).mul_left (((h10.pow_right).mul_right (h11.pow_right)))

end CFSG.LeanEval.Ore.SUn.Small2.Q3
