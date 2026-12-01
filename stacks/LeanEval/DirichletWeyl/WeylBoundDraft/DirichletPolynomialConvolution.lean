module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialMeanSquare
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.DirichletPolynomialConvolution

open ExponentialMeanSquare
open scoped BigOperators

/-- Ordered factor pairs restricted to the original polynomial's support. -/
def squarePairs (N k : ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N))).filter (fun p => p.1 * p.2 = k)

noncomputable def squareCoeff (N : ℕ) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ p ∈ squarePairs N k, a p.1 * a p.2

noncomputable def polynomial {q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q) * wave (-Real.log n) t

theorem mem_squarePairs {N k : ℕ} {p : ℕ × ℕ} :
    p ∈ squarePairs N k ↔ p.1 ∈ Finset.Icc 1 N ∧ p.2 ∈ Finset.Icc 1 N ∧ p.1 * p.2 = k := by
  simp only [squarePairs, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem product_mem_Icc {N : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N))) :
    p.1 * p.2 ∈ Finset.Icc 1 (N ^ 2) := by
  rcases Finset.mem_product.mp hp with ⟨hm, hn⟩
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
  exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩

/-- Regrouping the finite convolution against an arbitrary test function. -/
theorem squareCoeff_sum (N : ℕ) (a : ℕ → ℂ) (F : ℕ → ℂ) :
    (∑ k ∈ Finset.Icc 1 (N ^ 2), squareCoeff N a k * F k) =
      ∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)), a p.1 * a p.2 * F (p.1 * p.2) := by
  classical
  unfold squareCoeff
  simp only [Finset.sum_mul]
  calc
    _ = ∑ k ∈ Finset.Icc 1 (N ^ 2), ∑ p ∈ squarePairs N k,
        a p.1 * a p.2 * F (p.1 * p.2) := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro p hp
      rw [(mem_squarePairs.mp hp).2.2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun p hp => product_mem_Icc hp) _

/-- The negative logarithmic phase is multiplicative on positive integers. -/
theorem wave_log_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    wave (-Real.log (m * n : ℕ)) t = wave (-Real.log m) t * wave (-Real.log n) t := by
  have hlog : -Real.log (m * n : ℕ) = -Real.log m + -Real.log n := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring
  rw [hlog]
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Squaring a finite Dirichlet polynomial gives its finite multiplicative convolution. -/
theorem polynomial_square {q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    polynomial N a χ t ^ 2 =
      ∑ k ∈ Finset.Icc 1 (N ^ 2), squareCoeff N a k * χ (k : ZMod q) * wave (-Real.log k) t := by
  classical
  calc
    _ = ∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)),
        (a p.1 * χ (p.1 : ZMod q) * wave (-Real.log p.1) t) *
          (a p.2 * χ (p.2 : ZMod q) * wave (-Real.log p.2) t) := by
      rw [Finset.sum_product, polynomial, pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = ∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)),
        a p.1 * a p.2 * (χ (p.1 * p.2 : ℕ) * wave (-Real.log (p.1 * p.2 : ℕ)) t) := by
      apply Finset.sum_congr rfl
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hm, hn⟩
      have hm0 : 0 < p.1 := (Finset.mem_Icc.mp hm).1
      have hn0 : 0 < p.2 := (Finset.mem_Icc.mp hn).1
      rw [wave_log_mul _ _ hm0 hn0, Nat.cast_mul, map_mul]
      ring
    _ = _ := by
      rw [← squareCoeff_sum N a (fun k => χ (k : ZMod q) * wave (-Real.log k) t)]
      apply Finset.sum_congr rfl
      intro k hk
      ring

/-- The square as a direct input to the continuous exponential mean-square API. -/
theorem polynomial_square_eq_exponentialSum {q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    polynomial N a χ t ^ 2 = exponentialSum (Finset.Icc 1 (N ^ 2))
      (fun k => squareCoeff N a k * χ (k : ZMod q)) (fun k => -Real.log k) t :=
  polynomial_square N a χ t

/-- The exact finite fourth power is a mean-square integrand after convolution. -/
theorem norm_polynomial_fourth {q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖polynomial N a χ t‖ ^ 4 =
      ‖exponentialSum (Finset.Icc 1 (N ^ 2))
        (fun k => squareCoeff N a k * χ (k : ZMod q)) (fun k => -Real.log k) t‖ ^ 2 := by
  calc
    _ = ‖polynomial N a χ t ^ 2‖ ^ 2 := by rw [norm_pow]; ring
    _ = _ := by rw [polynomial_square_eq_exponentialSum]

/-- A product fiber injects into the divisors through its first coordinate. -/
theorem squarePairs_card_le (N k : ℕ) (hk : 0 < k) :
    (squarePairs N k).card ≤ k.divisors.card := by
  have hmap : Set.MapsTo (fun p : ℕ × ℕ => p.1) (squarePairs N k) k.divisors := by
    intro p hp
    apply Nat.mem_divisors.mpr
    exact ⟨⟨p.2, (mem_squarePairs.mp hp).2.2.symm⟩, Nat.ne_of_gt hk⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1) (squarePairs N k) := by
    intro p hp r hr he
    change p.1 = r.1 at he
    have hp' := mem_squarePairs.mp hp
    have hr' := mem_squarePairs.mp hr
    apply Prod.ext he
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p.1 from (Finset.mem_Icc.mp hp'.1).1)
    calc
      p.1 * p.2 = k := hp'.2.2
      _ = r.1 * r.2 := hr'.2.2.symm
      _ = p.1 * r.2 := by rw [he]
  exact Finset.card_le_card_of_injOn _ hmap hinj

/-- Pointwise square-root decay is preserved up to the divisor multiplicity. -/
theorem norm_squareCoeff_le (N : ℕ) (a : ℕ → ℂ)
    (ha : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2))
    (k : ℕ) (hk : 0 < k) :
    ‖squareCoeff N a k‖ ≤ (k.divisors.card : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hterm (p : ℕ × ℕ) (hp : p ∈ squarePairs N k) :
      ‖a p.1 * a p.2‖ ≤ (k : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hp' := mem_squarePairs.mp hp
    calc
      _ = ‖a p.1‖ * ‖a p.2‖ := norm_mul _ _
      _ ≤ (p.1 : ℝ) ^ (-(1 : ℝ) / 2) * (p.2 : ℝ) ^ (-(1 : ℝ) / 2) :=
        mul_le_mul (ha _ hp'.1) (ha _ hp'.2.1) (norm_nonneg _) (by positivity)
      _ = (k : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, hp'.2.2]
  calc
    _ ≤ ∑ p ∈ squarePairs N k, ‖a p.1 * a p.2‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ squarePairs N k, (k : ℝ) ^ (-(1 : ℝ) / 2) := Finset.sum_le_sum hterm
    _ = ((squarePairs N k).card : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 2) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast squarePairs_card_le N k hk) (by positivity)

/-- The squared convolution coefficients are bounded by the squared divisor function over k. -/
theorem norm_squareCoeff_sq_le (N : ℕ) (a : ℕ → ℂ)
    (ha : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2))
    (k : ℕ) (hk : 0 < k) :
    ‖squareCoeff N a k‖ ^ 2 ≤ (k.divisors.card : ℝ) ^ 2 / k := by
  have hs : ((k : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = (k : ℝ)⁻¹ := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
    norm_num [Real.rpow_neg_one]
  calc
    _ ≤ ((k.divisors.card : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_squareCoeff_le N a ha k hk)
    _ = _ := by rw [mul_pow, hs, div_eq_mul_inv]

end DirichletWeylBound.DirichletPolynomialConvolution
