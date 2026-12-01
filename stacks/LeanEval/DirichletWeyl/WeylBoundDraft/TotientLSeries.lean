module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TotientConvolution
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.TotientLSeries

open Complex ArithmeticFunction TotientConvolution

/-- Elementary linear growth of the actual normalized totient coefficient. -/
theorem norm_normalizedTotient_le (q n : ℕ) [NeZero q] :
    ‖normalizedTotient q n‖ ≤ ((q : ℝ)/(q.totient : ℝ)) * (n : ℝ) := by
  change ‖((q*n).totient : ℂ)/(q.totient : ℂ)‖ ≤ _
  simp only [norm_div, Complex.norm_natCast]
  calc
    ((q*n).totient : ℝ)/(q.totient : ℝ) ≤ ((q*n : ℕ) : ℝ)/(q.totient : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.totient_le (q*n)) (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

theorem normalizedTotient_summable (q : ℕ) [NeZero q] {z : ℂ} (hz : 2 < z.re) :
    LSeriesSummable (normalizedTotient q) z := by
  apply LSeriesSummable_of_le_const_mul_rpow hz
  refine ⟨(q : ℝ)/(q.totient : ℝ), fun n hn => ?_⟩
  simpa only [show (2 : ℝ)-1=1 by norm_num, Real.rpow_one] using norm_normalizedTotient_le q n

theorem principalAF_LSeries (q : ℕ) (z : ℂ) :
    LSeries (principalAF q) z = LSeries (fun n => (1 : DirichletCharacter ℂ q) n) z := by
  apply LSeries_congr
  intro n hn
  exact (DirichletCharacter.apply_eq_toArithmeticFunction_apply _ hn).symm

theorem principalAF_summable (q : ℕ) {z : ℂ} (hz : 1 < z.re) :
    LSeriesSummable (principalAF q) z := by
  apply (LSeriesSummable_congr z (fun {n} hn =>
    (DirichletCharacter.apply_eq_toArithmeticFunction_apply (1 : DirichletCharacter ℂ q) hn).symm)).mpr
  exact DirichletCharacter.LSeriesSummable_of_one_lt_re _ hz

/-- Shifting the identity coefficient produces the Riemann zeta function. -/
theorem identity_LSeries {z : ℂ} (hz : 2 < z.re) :
    LSeries (fun n : ℕ => (n : ℂ)) z = riemannZeta (z-1) := by
  rw [← LSeries_one_eq_riemannZeta (s := z-1) (by simp; linarith)]
  unfold LSeries
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n; simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [Pi.one_apply, Complex.cpow_sub _ _ hn', Complex.cpow_one]
  field_simp

/-- The quotient is obtained from the genuine, absolutely convergent convolution. -/
theorem normalizedTotient_LSeries (q : ℕ) [NeZero q] {z : ℂ} (hz : 2 < z.re) :
    LSeries (normalizedTotient q) z =
      riemannZeta (z-1)/(1 : DirichletCharacter ℂ q).LFunction z := by
  have h1 : 1 < z.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries _ h1]
  apply (eq_div_iff (DirichletCharacter.LSeries_ne_zero_of_one_lt_re _ h1)).mpr
  rw [← principalAF_LSeries, ← LSeries_convolution' (normalizedTotient_summable q hz)
    (principalAF_summable q h1), ArithmeticFunction.coe_mul, normalizedTotient_convolution]
  exact identity_LSeries hz

/-- Scaling the positive modulus extracts the exact level factor. -/
theorem totient_term_factor (q : ℕ) [NeZero q] (z : ℂ) (r : ℕ+) :
    ((q*r).totient : ℂ)/(q*r : ℂ)^z =
      ((q.totient : ℂ)/(q : ℂ)^z) * LSeries.term (normalizedTotient q) z r := by
  rw [LSeries.term_of_ne_zero r.ne_zero]
  change ((q*(r : ℕ)).totient : ℂ)/((q : ℂ)*(r : ℂ))^z =
    ((q.totient : ℂ)/(q : ℂ)^z) *
      ((((q*(r : ℕ)).totient : ℂ)/(q.totient : ℂ))/(r : ℂ)^z)
  rw [Complex.natCast_mul_natCast_cpow]
  field_simp [totient_ne_zero q]

/-- Absolute convergence follows from the proved linear coefficient bound. -/
theorem summable_totient_modulus (q : ℕ) [NeZero q] {z : ℂ} (hz : 2 < z.re) :
    Summable (fun r : ℕ+ => ((q*r).totient : ℂ)/(q*r : ℂ)^z) := by
  have h := (normalizedTotient_summable q hz).comp_injective PNat.coe_injective
  simpa only [totient_term_factor, Function.comp_apply] using! h.mul_left ((q.totient : ℂ)/(q : ℂ)^z)

theorem summable_norm_totient_modulus (q : ℕ) [NeZero q] {z : ℂ} (hz : 2 < z.re) :
    Summable (fun r : ℕ+ => ‖((q*r).totient : ℂ)/(q*r : ℂ)^z‖) :=
  (summable_totient_modulus q hz).norm

/-- The exact totient series at multiples of q, valid in its absolute convergence half-plane. -/
theorem totient_modulus_series (q : ℕ) [NeZero q] {z : ℂ} (hz : 2 < z.re) :
    (∑' r : ℕ+, ((q*r).totient : ℂ)/(q*r : ℂ)^z) =
      ((q.totient : ℂ)/(q : ℂ)^z) *
        riemannZeta (z-1)/(1 : DirichletCharacter ℂ q).LFunction z := by
  simp_rw [totient_term_factor]
  rw [tsum_mul_left, tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero _ _)]
  change _ * LSeries (normalizedTotient q) z = _
  rw [normalizedTotient_LSeries q hz]
  ring

end DirichletWeylBound.TotientLSeries
