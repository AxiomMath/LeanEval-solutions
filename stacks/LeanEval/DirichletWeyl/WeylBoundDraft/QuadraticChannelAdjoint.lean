module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticBoundedSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarFourierResolvent
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticChannelAdjoint
open Complex MeasureTheory CompactQuotientL2
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual Hilbert adjoint of quadratic original incomplete-Eisenstein synthesis. -/
def restriction : DomainL2 q →L[ℂ] CompactSmoothL2Tests.H :=
  (QuadraticBoundedSynthesis.synthesis χ).adjoint

/-- The genuine Fourier transform of the bounded quadratic adjoint. -/
def channelTransform : DomainL2 q →L[ℂ] ScalarFourierResolvent.H :=
  ScalarFourierResolvent.transform.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (restriction χ)

/-- The standard parameter is s=1/2+it, hence the exact Fourier rescaling. -/
def standardTransform (F : DomainL2 q) (t : ℝ) : ℂ :=
  channelTransform χ F (t / (2 * Real.pi))

lemma inner_restriction (F : DomainL2 q) (g : CompactSmoothL2Tests.H) :
    inner ℂ (restriction χ F) g = inner ℂ F (QuadraticBoundedSynthesis.synthesis χ g) :=
  (QuadraticBoundedSynthesis.synthesis χ).adjoint_inner_left g F

lemma norm_restriction_le (hχ : χ ^ 2 = 1) : ‖restriction χ‖ ≤ Real.sqrt 2 := by
  rw [restriction, ContinuousLinearMap.adjoint.norm_map]
  exact QuadraticBoundedSynthesis.norm_synthesis_le χ hχ

lemma norm_restriction_apply_le (hχ : χ ^ 2 = 1) (F : DomainL2 q) :
    ‖restriction χ F‖ ≤ Real.sqrt 2 * ‖F‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_restriction_le χ hχ) (norm_nonneg _))

lemma norm_restriction_sq_le (hχ : χ ^ 2 = 1) (F : DomainL2 q) :
    ‖restriction χ F‖ ^ 2 ≤ 2 * ‖F‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (restriction χ F))
    (norm_restriction_apply_le χ hχ F) 2
  simpa only [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] using h

lemma norm_channelTransform (F : DomainL2 q) :
    ‖channelTransform χ F‖ = ‖restriction χ F‖ :=
  ScalarFourierResolvent.transform.norm_map _

lemma integral_norm_sq_transform (F : DomainL2 q) :
    (∫ t : ℝ, ‖channelTransform χ F t‖ ^ 2) = ‖restriction χ F‖ ^ 2 := by
  rw [← norm_channelTransform χ F, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
  apply integral_congr_ae
  exact ae_of_all _ (fun t => norm_sq_eq_re_inner (𝕜 := ℂ) _)

lemma integrable_standard_norm_sq (F : DomainL2 q) :
    Integrable (fun t => ‖standardTransform χ F t‖ ^ 2) volume :=
  ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
    (channelTransform χ F))).mp (Lp.memLp _)).comp_div
      (mul_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos).ne'

/-- Exact Plancherel mass after the Haar change of variables, without an isometry assumption. -/
lemma integral_standard_norm_sq (F : DomainL2 q) :
    (∫ t : ℝ, ‖standardTransform χ F t‖ ^ 2) =
      (2 * Real.pi) * ‖restriction χ F‖ ^ 2 := by
  unfold standardTransform
  rw [Measure.integral_comp_div (fun t : ℝ => ‖channelTransform χ F t‖ ^ 2), abs_of_pos (mul_pos (by norm_num) Real.pi_pos),
    smul_eq_mul, integral_norm_sq_transform]

/-- True quadratic continuous Bessel bound on every original quotient vector. -/
theorem integral_standard_norm_sq_le (hχ : χ ^ 2 = 1) (F : DomainL2 q) :
    (∫ t : ℝ, ‖standardTransform χ F t‖ ^ 2) ≤ 4 * Real.pi * ‖F‖ ^ 2 := by
  rw [integral_standard_norm_sq]
  calc
    _ ≤ (2 * Real.pi) * (2 * ‖F‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_restriction_sq_le χ hχ F)
        (mul_nonneg (by norm_num) Real.pi_pos.le)
    _ = _ := by ring

end DirichletWeylBound.QuadraticChannelAdjoint
