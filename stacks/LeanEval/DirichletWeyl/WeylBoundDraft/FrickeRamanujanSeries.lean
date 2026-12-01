module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeRamanujan
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeRamanujanSeries
open Complex ArithmeticFunction FrickeRamanujan EisensteinTwistedMoebius

/-- The cusp-zero divisor polynomial has no Gauss transform, for either sign of n. -/
def divisorPolynomial {q : ℕ} (θ : DirichletCharacter ℂ q) (n : ℤ) (z : ℂ) : ℂ :=
  ∑ ell ∈ n.natAbs.divisors, θ (ell : ZMod q)*(ell : ℂ)^(1-z)

lemma divisorPolynomial_one {q : ℕ} (θ : DirichletCharacter ℂ q) (z : ℂ) :
    divisorPolynomial θ 1 z = 1 := by simp [divisorPolynomial]

lemma divisorPolynomial_neg {q : ℕ} (θ : DirichletCharacter ℂ q) (n : ℤ) (z : ℂ) :
    divisorPolynomial θ (-n) z = divisorPolynomial θ n z := by simp [divisorPolynomial]

lemma term_zero {q : ℕ} (θ : DirichletCharacter ℂ q) (n : ℤ) (z : ℂ)
    (ell : ℕ) (hell : ell ∉ n.natAbs.divisors) : LSeries.term (divisorAF θ n) z ell = 0 := by
  rw [LSeries.term_def₀ (divisorAF θ n).map_zero]
  change (if ell ∈ n.natAbs.divisors then _ else 0)*_=0
  rw [ite_eq_right hell,zero_mul]

lemma divisor_summable {q : ℕ} (θ : DirichletCharacter ℂ q) (n : ℤ) (z : ℂ) :
    LSeriesSummable (divisorAF θ n) z := summable_of_ne_finset_zero (term_zero θ n z)

lemma divisor_LSeries {q : ℕ} (θ : DirichletCharacter ℂ q) (n : ℤ) (z : ℂ) :
    LSeries (divisorAF θ n) z = divisorPolynomial θ n z := by
  rw [LSeries,tsum_eq_sum (term_zero θ n z)]
  apply Finset.sum_congr rfl
  intro ell hell
  have hell0 := (Nat.pos_of_mem_divisors hell).ne'
  have hc : (ell:ℂ)≠0 := by exact_mod_cast hell0
  rw [LSeries.term_of_ne_zero hell0]
  change (if ell ∈ n.natAbs.divisors then (ell:ℂ)*θ (ell:ZMod q) else 0)/_= _
  rw [ite_eq_left hell,Complex.cpow_sub _ _ hc,Complex.cpow_one]
  ring

/-- The literal Ramanujan Dirichlet-series summand with arbitrary modulus r>0. -/
def term {q : ℕ} (θ : DirichletCharacter ℂ q) (n : ℤ) (z : ℂ) (r : ℕ+) : ℂ :=
  θ ((r:ℕ):ZMod q)*ordinary r n/(r:ℂ)^z

lemma term_eq {q : ℕ} (θ : DirichletCharacter ℂ q) {n : ℤ} (hn : n≠0) (z : ℂ) (r : ℕ+) :
    term θ n z r = LSeries.term ((divisorAF θ n * mobiusTwist θ) : ArithmeticFunction ℂ) z r := by
  rw [term,convolution θ r hn,LSeries.term_of_ne_zero r.ne_zero]

lemma summable_term {q : ℕ} (θ : DirichletCharacter ℂ q) {n : ℤ} (hn : n≠0)
    {z : ℂ} (hz : 1<z.re) : Summable (term θ n z) := by
  have h := (ArithmeticFunction.LSeriesSummable_mul (divisor_summable θ n z)
    (mobiusTwist_summable θ hz)).comp_injective PNat.coe_injective
  change Summable (fun r : ℕ+ => term θ n z r)
  simpa only [term_eq θ hn,Function.comp_apply] using! h

lemma summable_norm_term {q : ℕ} (θ : DirichletCharacter ℂ q) {n : ℤ} (hn : n≠0)
    {z : ℂ} (hz : 1<z.re) : Summable (fun r : ℕ+ => ‖term θ n z r‖) :=
  (summable_term θ hn hz).norm

/-- The exact ordinary-Ramanujan quotient, with genuine continued L-function denominator. -/
theorem series_eq {q : ℕ} [NeZero q] (θ : DirichletCharacter ℂ q) {n : ℤ} (hn : n≠0)
    {z : ℂ} (hz : 1<z.re) :
    (∑' r : ℕ+, term θ n z r) = divisorPolynomial θ n z/θ.LFunction z := by
  simp_rw [term_eq θ hn]
  rw [tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero _ _)]
  change LSeries ((divisorAF θ n * mobiusTwist θ) : ArithmeticFunction ℂ) z = _
  rw [ArithmeticFunction.LSeries_mul' (divisor_summable θ n z) (mobiusTwist_summable θ hz),
    divisor_LSeries,mobiusTwist_LSeries θ hz]
  ring

end DirichletWeylBound.FrickeRamanujanSeries
