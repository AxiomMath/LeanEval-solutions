module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaDerivative
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2GammaDerivative

open Complex

noncomputable def parityShift {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ.Even then 0 else 1

lemma parityShift_re_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) :
    0 ≤ (parityShift χ).re := by
  classical
  unfold parityShift
  split_ifs <;> norm_num

lemma gammaFactor_eq {q : ℕ} (χ : DirichletCharacter ℂ q) :
    χ.gammaFactor = fun z => Gammaℝ (z + parityShift χ) := by
  classical
  funext z
  unfold DirichletCharacter.gammaFactor parityShift
  split_ifs <;> simp

/-- The π contribution is constant in the logarithmic derivative of Γℝ. -/
lemma logDeriv_GammaReal {z : ℂ} (hz : 0 < z.re) :
    logDeriv Gammaℝ z = (digamma (z/2) - log (Real.pi : ℂ)) / 2 := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpow := (((hasDerivAt_id z).neg).div_const (2 : ℂ)).const_cpow (Or.inl hp)
  have hgam : logDeriv (fun w : ℂ => Gamma (w/2)) z = digamma (z/2) * (1/2) := by
    have hc := logDeriv_comp (f := Gamma) (g := fun w : ℂ => w/2) (x := z)
      (differentiableAt_Gamma _ (nonpole_of_re_pos (by simpa using half_pos hz)))
      (differentiableAt_id.div_const (2 : ℂ))
    have hd : deriv (fun w : ℂ => w/2) z = 1/2 := by
      simpa using ((hasDerivAt_id z).div_const (2 : ℂ)).deriv
    rw [hd] at hc
    exact hc
  simp only [id_eq, Pi.neg_apply] at hpow
  change logDeriv (fun w : ℂ => (Real.pi : ℂ)^(-w/2) * Gamma (w/2)) z = _
  rw [logDeriv_fun_mul (f := fun w : ℂ => (Real.pi : ℂ)^(-w/2))
    (g := fun w : ℂ => Gamma (w/2)) z (by simp [cpow_eq_zero_iff, hp])
    (Gamma_ne_zero_of_re_pos (by simpa using half_pos hz)) hpow.differentiableAt
    ((differentiableAt_Gamma _ (nonpole_of_re_pos (by simpa using half_pos hz))).comp z
      (differentiableAt_id.div_const (2 : ℂ))), hgam, logDeriv_apply, hpow.deriv]
  have hpn : (Real.pi : ℂ)^(-z/2) ≠ 0 := by simp [cpow_eq_zero_iff, hp]
  field_simp
  ring

lemma psi_eq_digamma {q : ℕ} (χ : DirichletCharacter ℂ q) {z : ℂ}
    (hz : 0 < z.re) :
    psi χ z = (digamma ((z + parityShift χ)/2) - log (Real.pi : ℂ)) / 2 := by
  have hd : DifferentiableAt ℂ Gammaℝ (z+parityShift χ) :=
    AFEWeight.differentiableAt_GammaReal (by simpa only [add_re] using (add_pos_of_pos_of_nonneg hz (parityShift_re_nonneg χ)))
  rw [psi, gammaFactor_eq]
  change logDeriv (Gammaℝ ∘ (fun w => w+parityShift χ)) z = _
  rw [logDeriv_comp (g := fun w : ℂ => w+parityShift χ) hd (differentiableAt_id.add_const _)]
  simp only [deriv_add_const, deriv_id'', mul_one]
  exact logDeriv_GammaReal (by simpa only [add_re] using (add_pos_of_pos_of_nonneg hz (parityShift_re_nonneg χ)))

/-- The π terms cancel exactly, before any estimate of the Gamma quotient derivative. -/
lemma difference_eq_digamma {q : ℕ} (χ : DirichletCharacter ℂ q) {z s : ℂ}
    (hz : 0 < z.re) (hzs : 0 < (z+s).re) :
    difference χ z s =
      (digamma ((z+s+parityShift χ)/2) - digamma ((z+parityShift χ)/2))/2 := by
  rw [difference, psi_eq_digamma χ hzs, psi_eq_digamma χ hz]
  ring

lemma digamma_add_nat {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) (m : ℕ) :
    digamma (s + m) = digamma s + ∑ k ∈ Finset.range m, (s + k)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : ∀ j : ℕ, s + m ≠ -(j : ℂ) := by
      intro j h
      have : s = -((m + j : ℕ) : ℂ) := by push_cast; linear_combination h
      exact hs _ this
    rw [Nat.cast_succ, ← add_assoc, digamma_apply_add_one _ hm, ih, Finset.sum_range_succ]
    ring

/-- Even integer Mellin shifts reduce the true logarithmic-derivative difference to a finite sum. -/
lemma difference_even_nat {q : ℕ} (χ : DirichletCharacter ℂ q) {z : ℂ}
    (hz : 0 < z.re) (m : ℕ) :
    difference χ z (2*(m : ℂ)) =
      (∑ k ∈ Finset.range m, ((z+parityShift χ)/2 + k)⁻¹)/2 := by
  have hp := parityShift_re_nonneg χ
  have hm : 0 ≤ (2*(m : ℂ)).re := by simp
  have hzs : 0 < (z+2*(m : ℂ)).re := by rw [add_re]; linarith
  have hzpar : 0 < ((z+parityShift χ)/2).re := by
    simp only [div_ofNat_re, add_re]
    positivity
  rw [difference_eq_digamma χ hz hzs]
  rw [show (z+2*(m : ℂ)+parityShift χ)/2 = (z+parityShift χ)/2 + m by ring,
    digamma_add_nat (nonpole_of_re_pos hzpar)]
  ring

end DirichletWeylBound.GL2GammaDerivative
