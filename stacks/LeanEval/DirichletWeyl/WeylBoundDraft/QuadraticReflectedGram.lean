module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticReflectedIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactFourierPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticReflectedGram
open Complex Real MeasureTheory Set EisensteinCriticalDomain CompactFourierPairing
open scoped FourierTransform ComplexConjugate ContDiff

def scattering (q : ℕ) (ξ : ℝ) : ℂ :=
  QuadraticScatteringRemoval.scalar q (criticalPoint (2 * Real.pi * ξ))

def reflected (q : ℕ) (g h : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (𝓕 g ξ * conj (𝓕 h (-ξ))) * scattering q ξ

lemma continuous_scattering (q : ℕ) (hq : q ≠ 0) : Continuous (scattering q) := by
  apply continuous_iff_continuousAt.mpr
  intro ξ
  have hn : criticalPoint (2 * Real.pi * ξ) ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
  exact (QuadraticScatteringRemoval.differentiable_scalar q hq (by simp) hn).continuousAt.comp
    (f := fun x : ℝ => criticalPoint (2 * Real.pi * x)) (by unfold criticalPoint; fun_prop)

lemma norm_scattering {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (ξ : ℝ) :
    ‖scattering q ξ‖ ≤ 1 := QuadraticScatteringRemoval.norm_scalar_critical_le_one χ hχ _

lemma integrable_reflected {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (g h : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {a b c d : ℝ} (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc c d) :
    Integrable (reflected q g h) := by
  have hp := integrable_reflected_pair g h hg hh hgs hhs
  apply hp.norm.mono' (hp.aestronglyMeasurable.mul (continuous_scattering q (NeZero.ne q)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun ξ => by
    dsimp only [Pi.mul_apply]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_scattering χ hχ ξ))

/-- The genuine original constant-subtracted quadratic packet Gram is ordinary L2 plus reflection. -/
lemma gram {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (g h : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {a b c d : ℝ} (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc c d) :
    inner ℂ (QuadraticConstantConsumer.value χ h hh.continuous hhs)
      (QuadraticConstantConsumer.value χ g hg.continuous hgs) =
      (∫ x : ℝ, g x * conj (h x)) + ∫ ξ : ℝ, reflected q g h ξ := by
  rw [QuadraticReflectedIntegral.inner_eq_integral χ hχ g h hg hh.continuous hgs hhs]
  have he : (fun ξ : ℝ => 𝓕 g ξ * (conj (𝓕 h ξ) +
      QuadraticScatteringRemoval.scalar q (criticalPoint (2 * Real.pi * ξ)) * conj (𝓕 h (-ξ)))) =
      fun ξ => 𝓕 g ξ * conj (𝓕 h ξ) + reflected q g h ξ := by
    funext ξ
    unfold reflected scattering
    ring
  rw [he, integral_add (integrable_pair g h hg hh hgs hhs)
    (integrable_reflected χ hχ g h hg hh hgs hhs), integral_pair g h hg hh hgs hhs]

lemma scattering_ae_actual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) :
    scattering q =ᵐ[volume] fun ξ : ℝ => QuadraticScatteringScalar.scalar χ (2 * Real.pi * ξ) := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with ξ hξ
  exact QuadraticScatteringRemoval.scalar_eq_critical χ hχ
    (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ)

/-- The same reflected Gram written with the frozen actual scattering scalar; the removable value at zero has no effect. -/
lemma gram_actual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (g h : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {a b c d : ℝ} (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc c d) :
    inner ℂ (QuadraticConstantConsumer.value χ h hh.continuous hhs)
      (QuadraticConstantConsumer.value χ g hg.continuous hgs) =
      (∫ x : ℝ, g x * conj (h x)) +
        ∫ ξ : ℝ, (𝓕 g ξ * conj (𝓕 h (-ξ))) * QuadraticScatteringScalar.scalar χ (2 * Real.pi * ξ) := by
  rw [gram χ hχ g h hg hh hgs hhs]
  congr 1
  apply integral_congr_ae
  filter_upwards [scattering_ae_actual χ hχ] with ξ hξ
  simp only [reflected, hξ]

end DirichletWeylBound.QuadraticReflectedGram
