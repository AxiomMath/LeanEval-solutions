module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinTwistedRamanujan
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinTwistedMoebius
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinNonzeroLSeries

open Complex ArithmeticFunction EisensteinResidueSums EisensteinTwistedRamanujan EisensteinTwistedMoebius

/-- The genuinely finite divisor coefficient, with zero arithmetic-function value at zero. -/
def divisorAF {q : ℕ} [NeZero q] (θ : DirichletCharacter ℂ q) (n : ℤ) : ArithmeticFunction ℂ :=
  ⟨fun ell => if ell ∈ n.natAbs.divisors then
    (ell : ℂ)*gaussTransform θ (n/(ell : ℤ)) else 0, by simp⟩

/-- Its exact finite Dirichlet polynomial, including the factor ell^(1-z). -/
def divisorPolynomial {q : ℕ} [NeZero q] (θ : DirichletCharacter ℂ q) (n : ℤ) (z : ℂ) : ℂ :=
  ∑ ell ∈ n.natAbs.divisors, (ell : ℂ)^(1-z)*gaussTransform θ (n/(ell : ℤ))

theorem divisorAF_term_zero {q : ℕ} [NeZero q] (θ : DirichletCharacter ℂ q) (n : ℤ) (z : ℂ)
    (ell : ℕ) (hell : ell ∉ n.natAbs.divisors) : LSeries.term (divisorAF θ n) z ell = 0 := by
  rw [LSeries.term_def₀ (divisorAF θ n).map_zero]
  change (if ell ∈ n.natAbs.divisors then _ else 0)*_ = 0
  rw [ite_eq_right hell,zero_mul]

/-- Finite support gives absolute convergence for every complex argument. -/
theorem divisorAF_summable {q : ℕ} [NeZero q] (θ : DirichletCharacter ℂ q) (n : ℤ) (z : ℂ) :
    LSeriesSummable (divisorAF θ n) z :=
  summable_of_ne_finset_zero (divisorAF_term_zero θ n z)

theorem divisorAF_LSeries {q : ℕ} [NeZero q] (θ : DirichletCharacter ℂ q) (n : ℤ) (z : ℂ) :
    LSeries (divisorAF θ n) z = divisorPolynomial θ n z := by
  rw [LSeries,tsum_eq_sum (divisorAF_term_zero θ n z)]
  apply Finset.sum_congr rfl
  intro ell hell
  have hell0 : ell ≠ 0 := (Nat.pos_of_mem_divisors hell).ne'
  have hc : (ell : ℂ) ≠ 0 := by exact_mod_cast hell0
  rw [LSeries.term_of_ne_zero hell0]
  change (if ell ∈ n.natAbs.divisors then (ell : ℂ)*gaussTransform θ (n/(ell : ℤ)) else 0)/_ = _
  rw [ite_eq_left hell,Complex.cpow_sub _ _ hc,Complex.cpow_one]
  ring

/-- The actual finite identity is precisely Dirichlet convolution for a nonzero signed mode. -/
theorem ramanujan_convolution {q r : ℕ} [NeZero q] [NeZero r]
    (θ : DirichletCharacter ℂ q) {n : ℤ} (hn : n ≠ 0) :
    ramanujan (r := r) θ n = (divisorAF θ n * mobiusTwist θ) r := by
  classical
  rw [ramanujan_divisor_formula,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => divisorAF θ n a*mobiusTwist θ b)]
  apply Finset.sum_congr rfl
  intro ell hell
  have hN : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  change (if ell ∣ n.natAbs then _ else 0) =
    (if ell ∈ n.natAbs.divisors then _ else 0)*((moebius (r/ell) : ℂ)*θ ((r/ell : ℕ) : ZMod q))
  by_cases he : ell ∣ n.natAbs
  · rw [ite_eq_left he,ite_eq_left (Nat.mem_divisors.mpr ⟨he,hN⟩)]
    ring
  · rw [ite_eq_right he,ite_eq_right (fun h => he (Nat.dvd_of_mem_divisors h)),zero_mul]

/-- Actual modulus term, with independent complex Dirichlet-series variable z. -/
def modulusTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) (n : ℤ) (r : ℕ+) : ℂ :=
  KloostermanPoisson.twistedKloosterman (r := (r : ℕ)) χ (n : ZMod (q*(r : ℕ))) 0 /
    (((q*(r : ℕ) : ℕ) : ℂ)^z)

theorem modulusTerm_factor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ)
    {n : ℤ} (hn : n ≠ 0) (r : ℕ+) :
    modulusTerm χ z n r = (q : ℂ)^(-z) *
      LSeries.term ((divisorAF (χ^2) n * mobiusTwist (χ^2)) : ArithmeticFunction ℂ) z r := by
  rw [modulusTerm,twistedKloosterman_eq_ramanujan,ramanujan_convolution (χ^2) hn,
    LSeries.term_of_ne_zero r.ne_zero,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,
    Complex.cpow_neg]
  ring

/-- The finite convolution sharpens genuine absolute convergence to Re(z)>1. -/
theorem summable_modulusTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 1 < z.re) {n : ℤ} (hn : n ≠ 0) :
    Summable (modulusTerm χ z n) := by
  have h := (ArithmeticFunction.LSeriesSummable_mul (divisorAF_summable (χ^2) n z)
    (mobiusTwist_summable (χ^2) hz)).comp_injective PNat.coe_injective
  change Summable (fun r : ℕ+ => modulusTerm χ z n r)
  simpa only [modulusTerm_factor χ z hn,Function.comp_apply] using! h.mul_left ((q : ℂ)^(-z))

theorem summable_norm_modulusTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 1 < z.re) {n : ℤ} (hn : n ≠ 0) :
    Summable (fun r : ℕ+ => ‖modulusTerm χ z n r‖) :=
  (summable_modulusTerm χ hz hn).norm

/-- The exact quotient uses the true continued L-function of chi squared, not its inverse. -/
theorem modulus_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 1 < z.re) {n : ℤ} (hn : n ≠ 0) :
    (∑' r : ℕ+, modulusTerm χ z n r) =
      (q : ℂ)^(-z)*divisorPolynomial (χ^2) n z/(χ^2).LFunction z := by
  simp_rw [modulusTerm_factor χ z hn]
  rw [tsum_mul_left,tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero _ _)]
  change _ * LSeries ((divisorAF (χ^2) n * mobiusTwist (χ^2)) : ArithmeticFunction ℂ) z = _
  rw [ArithmeticFunction.LSeries_mul' (divisorAF_summable (χ^2) n z)
    (mobiusTwist_summable (χ^2) hz),divisorAF_LSeries,mobiusTwist_LSeries (χ^2) hz]
  ring

end DirichletWeylBound.EisensteinNonzeroLSeries
