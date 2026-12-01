module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticMellinFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticConstantConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticReflectedIntegral
open Complex Real MeasureTheory Set QuadraticLogMoment QuadraticMellinFourier EisensteinCriticalDomain
open scoped FourierTransform ComplexConjugate ContDiff

lemma rescale_critical (F : ℂ → ℂ) :
    (2 * Real.pi : ℂ)⁻¹ * VerticalContour.verticalIntegral F (1 / 2) =
      ∫ ξ : ℝ, F (criticalPoint (2 * Real.pi * ξ)) := by
  have h := Measure.integral_comp_mul_left (fun t : ℝ => F (criticalPoint t)) (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)), Complex.real_smul] at h
  simpa only [VerticalContour.verticalIntegral, criticalPoint, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_one, mul_comm I] using h.symm

/-- The original constant-subtracted packet has the actual two-term Fourier Gram integrand. -/
lemma inner_eq_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (g h : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hh : Continuous h)
    {a b c d : ℝ} (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc c d) :
    inner ℂ (QuadraticConstantConsumer.value χ h hh hhs)
      (QuadraticConstantConsumer.value χ g hg.continuous hgs) =
      ∫ ξ : ℝ, 𝓕 g ξ * (conj (𝓕 h ξ) +
        QuadraticScatteringRemoval.scalar q (criticalPoint (2 * Real.pi * ξ)) * conj (𝓕 h (-ξ))) := by
  rw [QuadraticConstantConsumer.gram_log χ hχ, ← moment_profile, ← moment_profile]
  rw [QuadraticPoincareContour.gram_critical χ hχ (profile g) (profile h) (smooth_profile g hg hgs)
    (continuous_profile h hh hhs) (Real.exp_pos a) (Real.exp_pos c) (support_profile g hgs) (support_profile h hhs),
    rescale_critical]
  simp_rw [kernel_profile q g h hg.continuous hh hgs hhs]

end DirichletWeylBound.QuadraticReflectedIntegral
