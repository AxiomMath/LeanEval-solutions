module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticPoincareContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticLogFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticMellinFourier
open Complex Real MeasureTheory Set QuadraticLogMoment EisensteinCriticalDomain
open scoped FourierTransform ComplexConjugate ContDiff

lemma smooth_profile (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) : ContDiff ℝ ∞ (profile g) :=
  Complex.ofRealCLM.contDiff.mul (LogarithmicInverseTests.contDiff_unlift hg hs)

lemma critical_mellin_kernel (φ : ℝ → ℂ) (t : ℝ) {y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ (-criticalPoint t - 1) • φ y = φ y / (y : ℂ) ^ 2 * conj ((y : ℂ) ^ criticalPoint t) := by
  have he : -criticalPoint t - 1 = conj (criticalPoint t) - 2 := by
    simp only [criticalPoint, map_add, map_div₀, map_one, map_ofNat, map_mul, conj_I, conj_ofReal]
    ring
  rw [he, cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hy.ne'), cpow_ofNat,
    Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_ne_zero.symm),
    conj_ofReal, smul_eq_mul]
  ring

lemma mellin_profile (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) (ξ : ℝ) :
    mellin (profile g) (-criticalPoint (2 * Real.pi * ξ)) = 𝓕 g ξ := by
  rw [mellin]
  calc
    _ = ∫ y in Ioi (0 : ℝ), profile g y / (y : ℂ) ^ 2 *
        conj ((y : ℂ) ^ criticalPoint (2 * Real.pi * ξ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      exact critical_mellin_kernel (profile g) _ hy
    _ = _ := by simpa using QuadraticLogFourier.two_power_integral g hg hs ξ 0

lemma power_profile (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) (ξ : ℝ) :
    QuadraticMellinPair.power (profile g) (criticalPoint (2 * Real.pi * ξ)) = conj (𝓕 g ξ) := by
  have h := QuadraticLogFourier.two_power_integral g hg hs ξ 0
  simp only [zero_mul, add_zero, map_zero] at h
  rw [QuadraticMellinPair.power_eq_integral, ← h, ← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by
    dsimp only
    simp only [map_mul, map_div₀, map_pow, conj_ofReal, starRingEnd_self_apply]
    ring)

/-- Exact full critical Mellin kernel: Fourier plus the actual reflected scattering contribution. -/
lemma kernel_profile (q : ℕ) (g h : ℝ → ℂ) (hg : Continuous g) (hh : Continuous h)
    {a b c d : ℝ} (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc c d) (ξ : ℝ) :
    QuadraticMellinKernel.kernel q (profile g) (profile h) (criticalPoint (2 * Real.pi * ξ)) =
      𝓕 g ξ * (conj (𝓕 h ξ) +
        QuadraticScatteringRemoval.scalar q (criticalPoint (2 * Real.pi * ξ)) * conj (𝓕 h (-ξ))) := by
  rw [QuadraticMellinKernel.kernel, QuadraticMellinPair.regularPair, mellin_profile g hg hgs,
    power_profile h hh hhs]
  rw [show 1 - criticalPoint (2 * Real.pi * ξ) = criticalPoint (2 * Real.pi * (-ξ)) by
    unfold criticalPoint
    push_cast
    ring, power_profile h hh hhs]

end DirichletWeylBound.QuadraticMellinFourier
