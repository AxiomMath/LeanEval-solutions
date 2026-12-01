module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DirichletPolynomialConvolution
public import LeanEval.DirichletWeyl.WeylBoundDraft.DivisorBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.HybridDirichletMeanSquare

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.DirichletPolynomialFourthMoment

open DirichletPolynomialConvolution ExponentialMeanSquare MeasureTheory
open HybridCharacterMeanSquare

/-- Finite Dirichlet polynomials are continuous for every modulus. -/
theorem continuous_polynomial {q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) : Continuous (polynomial N a χ) :=
  continuous_exponentialSum (Finset.Icc 1 N) (fun n => a n * χ (n : ZMod q))
    (fun n => -Real.log n)

theorem intervalIntegrable_fourth {q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (A B : ℝ) :
    IntervalIntegrable (fun t => ‖polynomial N a χ t‖ ^ 4) volume A B :=
  ((continuous_polynomial N a χ).norm.pow 4).intervalIntegrable A B

/-- The squared polynomial is exactly the input used by the hybrid character mean square. -/
theorem polynomial_square_eq_characterPolynomial {q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    polynomial N a χ t ^ 2 = characterPolynomial (Finset.Icc 1 (N ^ 2))
      (squareCoeff N a) (fun n => -Real.log n) χ t := by
  rw [polynomial_square]
  unfold characterPolynomial
  apply Finset.sum_congr rfl
  intro n hn
  ring

theorem norm_polynomial_fourth_eq_characterPolynomial {q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖polynomial N a χ t‖ ^ 4 =
      ‖characterPolynomial (Finset.Icc 1 (N ^ 2)) (squareCoeff N a)
        (fun n => -Real.log n) χ t‖ ^ 2 := by
  calc
    _ = ‖polynomial N a χ t ^ 2‖ ^ 2 := by rw [norm_pow]; ring
    _ = _ := by rw [polynomial_square_eq_characterPolynomial]

/-- Convolution coefficient energy grows slower than every positive power of the length. -/
theorem exists_squareCoeff_energy (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ a : ℕ → ℂ,
      (∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2)) →
      (∑ k ∈ Finset.Icc 1 (N ^ 2), ‖squareCoeff N a k‖ ^ 2) ≤ C * (N : ℝ) ^ δ := by
  obtain ⟨C, hC, hbound⟩ := DivisorBound.exists_divisor_square_weighted_sum (δ / 2) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro N hN a ha
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 (N ^ 2), (k.divisors.card : ℝ) ^ 2 / k := by
      exact Finset.sum_le_sum fun k hk => norm_squareCoeff_sq_le N a ha k (Finset.mem_Icc.mp hk).1
    _ ≤ C * ((N ^ 2 : ℕ) : ℝ) ^ (δ / 2) := hbound (N ^ 2) (by nlinarith)
    _ = C * (N : ℝ) ^ δ := by
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg N)]
      congr 2
      norm_num
      ring

/-- Logarithmic loss at the squared length is absorbed by a positive power of the length. -/
theorem log_square_length_le (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : 1 ≤ N) :
    1 + Real.log ((N : ℝ) ^ 2 + 1) ≤
      (1 + Real.log 2 + 2 / δ) * (N : ℝ) ^ δ := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hNr
  have hlog : Real.log ((N : ℝ) ^ 2 + 1) ≤ Real.log 2 + 2 * Real.log N := by
    calc
      _ ≤ Real.log (2 * (N : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  have hpow : 1 ≤ (N : ℝ) ^ δ := Real.one_le_rpow hNr hδ.le
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogN := Real.log_le_rpow_div (Nat.cast_nonneg N) hδ
  have hconst : 1 + Real.log 2 ≤ (1 + Real.log 2) * (N : ℝ) ^ δ :=
    le_mul_of_one_le_right (by positivity) hpow
  calc
    _ ≤ 1 + Real.log 2 + 2 * ((N : ℝ) ^ δ / δ) := by linarith
    _ ≤ (1 + Real.log 2) * (N : ℝ) ^ δ + 2 * ((N : ℝ) ^ δ / δ) :=
      by linarith
    _ = _ := by ring

/-- The hybrid mean-square prefactor at length N² with its logarithm absorbed. -/
theorem hybrid_prefactor_le (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : 1 ≤ N)
    (Q T : ℝ) (hQ : 0 ≤ Q) (hT : 0 ≤ T) :
    2 * Q * T + 4 * (N : ℝ) ^ 2 * (1 + Real.log ((N : ℝ) ^ 2 + 1)) ≤
      (4 * (1 + Real.log 2 + 2 / δ)) * (Q * T + (N : ℝ) ^ 2) * (N : ℝ) ^ δ := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow : 1 ≤ (N : ℝ) ^ δ := Real.one_le_rpow hNr hδ.le
  have hD : 1 ≤ 1 + Real.log 2 + 2 / δ := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : 0 ≤ 2 / δ := by positivity
    linarith
  have hDP : 1 ≤ (1 + Real.log 2 + 2 / δ) * (N : ℝ) ^ δ :=
    one_le_mul_of_one_le_of_one_le hD hpow
  have hQT : 0 ≤ Q * T := mul_nonneg hQ hT
  have hfirst : 2 * Q * T ≤ 4 * (Q * T) * ((1 + Real.log 2 + 2 / δ) * (N : ℝ) ^ δ) := by
    nlinarith [mul_le_mul_of_nonneg_left hDP hQT]
  have hsecond := mul_le_mul_of_nonneg_left (log_square_length_le δ hδ N hN)
    (show 0 ≤ 4 * (N : ℝ) ^ 2 by positivity)
  nlinarith

/-- Two half-epsilon losses absorb both convolution energy and the spacing logarithm. -/
theorem hybrid_energy_absorption (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 1 ≤ N)
    (Q T C E : ℝ) (hQ : 0 ≤ Q) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (henergy : E ≤ C * (N : ℝ) ^ (ε / 2)) :
    (2 * Q * T + 4 * (N : ℝ) ^ 2 * (1 + Real.log ((N : ℝ) ^ 2 + 1))) * E ≤
      (4 * (1 + Real.log 2 + 2 / (ε / 2)) * C) *
        (Q * T + (N : ℝ) ^ 2) * (N : ℝ) ^ ε := by
  have he2 : 0 < ε / 2 := by positivity
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  calc
    _ ≤ ((4 * (1 + Real.log 2 + 2 / (ε / 2))) *
        (Q * T + (N : ℝ) ^ 2) * (N : ℝ) ^ (ε / 2)) * E :=
      mul_le_mul_of_nonneg_right (hybrid_prefactor_le (ε / 2) he2 N hN Q T hQ hT) hE
    _ ≤ ((4 * (1 + Real.log 2 + 2 / (ε / 2))) *
        (Q * T + (N : ℝ) ^ 2) * (N : ℝ) ^ (ε / 2)) * (C * (N : ℝ) ^ (ε / 2)) :=
      mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = _ := by
      calc
        _ = (4 * (1 + Real.log 2 + 2 / (ε / 2)) * C) * (Q * T + (N : ℝ) ^ 2) *
            ((N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hNpos]
          congr 2
          ring

/-- The character-averaged finite fourth moment bounded by the actual convolution energy. -/
theorem character_fourth_energy {q : ℕ} [NeZero q] (N : ℕ) (a : ℕ → ℂ)
    (T : ℝ) (hT : 0 ≤ T) :
    (∑ χ : DirichletCharacter ℂ q, ∫ t in -T..T, ‖polynomial N a χ t‖ ^ 4) ≤
      (2 * (q : ℝ) * T + 4 * (N : ℝ) ^ 2 * (1 + Real.log ((N : ℝ) ^ 2 + 1))) *
        ∑ k ∈ Finset.Icc 1 (N ^ 2), ‖squareCoeff N a k‖ ^ 2 := by
  simp_rw [norm_polynomial_fourth_eq_characterPolynomial]
  have h := HybridDirichletMeanSquare.hybrid_mean_square_le
    (q := q) (N ^ 2) (squareCoeff N a) T hT
  have hcast : ((N ^ 2 : ℕ) : ℝ) = (N : ℝ) ^ 2 := by push_cast; rfl
  simpa only [hcast] using h

/-- Uniform finite Dirichlet-polynomial fourth moment, averaged over all characters. -/
theorem exists_character_fourth_moment (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (N : ℕ), 1 ≤ N → ∀ (T : ℝ), 1 ≤ T →
      ∀ a : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2)) →
      (∑ χ : DirichletCharacter ℂ q, ∫ t in -T..T, ‖polynomial N a χ t‖ ^ 4) ≤
        C * ((q : ℝ) * T + (N : ℝ) ^ 2) * (N : ℝ) ^ ε := by
  have he2 : 0 < ε / 2 := by positivity
  obtain ⟨C, hC, henergy⟩ := exists_squareCoeff_energy (ε / 2) he2
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨4 * (1 + Real.log 2 + 2 / (ε / 2)) * C, by positivity, ?_⟩
  intro q inst N hN T hT a ha
  have hT0 : 0 ≤ T := by linarith
  exact (character_fourth_energy (q := q) N a T hT0).trans
    (hybrid_energy_absorption ε hε N hN (q : ℝ) T C
      (∑ k ∈ Finset.Icc 1 (N ^ 2), ‖squareCoeff N a k‖ ^ 2)
      (Nat.cast_nonneg q) hT0 (Finset.sum_nonneg fun k hk => sq_nonneg _)
      (henergy N hN a ha))

end DirichletWeylBound.DirichletPolynomialFourthMoment
