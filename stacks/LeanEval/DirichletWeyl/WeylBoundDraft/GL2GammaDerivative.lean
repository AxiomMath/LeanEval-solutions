module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2ComplexWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaDerivativeScalar

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2GammaDerivative

open Complex

/-- The logarithmic derivative of the actual Dirichlet Gamma factor. -/
noncomputable def psi {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  logDeriv χ.gammaFactor

/-- Cancellation between numerator and denominator is kept before taking norms. -/
noncomputable def difference {q : ℕ} (χ : DirichletCharacter ℂ q) (w s : ℂ) : ℂ :=
  psi χ (w+s) - psi χ w

lemma hasDerivAt_ratio {q : ℕ} (χ : DirichletCharacter ℂ q) {w s : ℂ}
    (hw : 0 < w.re) (hws : 0 < (w+s).re) :
    HasDerivAt (fun z : ℂ => χ.gammaFactor (z+s) / χ.gammaFactor z)
      ((χ.gammaFactor (w+s) / χ.gammaFactor w) * difference χ w s) w := by
  simpa only [difference, psi] using hasDerivAt_shift_ratio
    (AFEWeight.differentiableAt_gammaFactor χ hw) (AFEWeight.differentiableAt_gammaFactor χ hws)
    (gammaFactor_ne_zero_of_re_pos χ hw) (gammaFactor_ne_zero_of_re_pos χ hws)

/-- Both signs of the original GL₂ quotient, with their opposite chain-rule factors. -/
lemma hasDerivAt_pairRatio {q : ℕ} (χ : DirichletCharacter ℂ q) {z s : ℂ}
    (hp : 0 < (GL2ComplexWeight.point z).re)
    (hm : 0 < (GL2ComplexWeight.point (-z)).re)
    (hps : 0 < (GL2ComplexWeight.point z+s).re)
    (hms : 0 < (GL2ComplexWeight.point (-z)+s).re) :
    HasDerivAt (fun w : ℂ => GL2ComplexWeight.pairRatio χ w s)
      (I * GL2ComplexWeight.pairRatio χ z s *
        (difference χ (GL2ComplexWeight.point z) s -
         difference χ (GL2ComplexWeight.point (-z)) s)) z := by
  have hd : HasDerivAt GL2ComplexWeight.point I z := by
    have := ((hasDerivAt_id z).const_mul I).const_add (1/2 : ℂ)
    exact this.congr_deriv (by simp)
  have hn : HasDerivAt (fun w : ℂ => GL2ComplexWeight.point (-w)) (-I) z := by
    have := (((hasDerivAt_id z).neg).const_mul I).const_add (1/2 : ℂ)
    exact this.congr_deriv (by simp)
  have h := ((hasDerivAt_ratio χ hp hps).comp z hd).mul
    ((hasDerivAt_ratio χ hm hms).comp z hn)
  refine HasDerivAt.congr_deriv (f := fun w : ℂ => GL2ComplexWeight.pairRatio χ w s) h ?_
  simp only [Function.comp_apply, GL2ComplexWeight.pairRatio, GL2ComplexWeight.reciprocalGammaFactor,
    div_eq_mul_inv]
  ring

lemma point_real_re (t : ℝ) : (GL2ComplexWeight.point (t : ℂ)).re = 1/2 := by
  simp [GL2ComplexWeight.point]

/-- An exact derivative of the actual Mellin integrand, with every y-jet multiplier retained. -/
lemma hasDerivAt_scaledIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (t y : ℝ) {s : ℂ} (hs : -(1/2 : ℝ) < s.re) :
    HasDerivAt (fun z : ℂ => GL2ComplexWeight.scaledIntegrand χ j k z y s)
      (GL2AFEWeightDerivative.multiplier k s *
        ((y : ℂ)^(-s) *
          ((j : ℂ) * GL2ComplexWeight.pairRatio χ (t : ℂ) s ^ (j-1) *
            (I * GL2ComplexWeight.pairRatio χ (t : ℂ) s *
              (difference χ (GL2ComplexWeight.point (t : ℂ)) s -
               difference χ (GL2ComplexWeight.point (-(t : ℂ))) s))) *
          exp (((2*j : ℕ) : ℂ)*s^2) / s)) (t : ℂ) := by
  have hp := point_real_re t
  have hm : (GL2ComplexWeight.point (-(t : ℂ))).re = 1/2 := by
    simpa using point_real_re (-t)
  have hd := hasDerivAt_pairRatio χ (s := s) (by rw [hp]; norm_num)
    (by rw [hm]; norm_num) (by rw [add_re, hp]; linarith)
    (by rw [add_re, hm]; linarith)
  exact ((((hd.pow j).const_mul _).mul_const _).div_const _).const_mul _

/-- Restriction to the original real spectral parameter introduces no replacement weight. -/
lemma hasDerivAt_scaledIntegrand_real {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (t y : ℝ) {s : ℂ} (hs : -(1/2 : ℝ) < s.re) :
    HasDerivAt (fun u : ℝ => GL2AFEWeightDerivative.multiplier k s *
        GL2AFEWeight.integrand χ j u y s)
      (GL2AFEWeightDerivative.multiplier k s *
        ((y : ℂ)^(-s) *
          ((j : ℂ) * GL2AFEWeight.pairRatio χ t s ^ (j-1) *
            (I * GL2AFEWeight.pairRatio χ t s *
              (difference χ (AFEWeight.criticalPoint t) s -
               difference χ (AFEWeight.criticalPoint (-t)) s))) *
          exp (((2*j : ℕ) : ℂ)*s^2) / s)) t := by
  simpa only [GL2ComplexWeight.scaledIntegrand, GL2ComplexWeight.integrand_real,
    GL2ComplexWeight.pairRatio_real, GL2ComplexWeight.point, AFEWeight.criticalPoint,
    Complex.ofReal_neg] using (hasDerivAt_scaledIntegrand χ j k t y hs).comp_ofReal

end DirichletWeylBound.GL2GammaDerivative
