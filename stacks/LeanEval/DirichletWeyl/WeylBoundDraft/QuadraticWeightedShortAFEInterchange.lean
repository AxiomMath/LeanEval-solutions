module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticWeightedShortAFETrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedShortAFEConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticWeightedShortAFEInterchange
open Complex MeasureTheory CubicAFEIndex OriginalWeightedShortAFETrace
open InfiniteWeightedShortAFEConvergence
variable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Actual quadratic selected density with the literal four-index cubic AFE coefficient. -/
def density (p : EisensteinAFE.CubicIndex q) (t : ℝ) : ℂ :=
  coefficient p*QuadraticSelectedL1.density χ (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p) t

lemma density_ae (hχ : χ^2=1) (p : EisensteinAFE.CubicIndex q) :
    density T Δ hΔ hT χ p=ᵐ[volume] fun t => coefficient p*WeightedShortCubicNormalization.continuousProduct T Δ χ p t :=
by
  filter_upwards [QuadraticWeightedShortAFETrace.density_ae T Δ hΔ hT χ hχ p] with t ht
  exact congrArg (fun z : ℂ => coefficient p*z) ht

lemma density_integrable (p : EisensteinAFE.CubicIndex q) : Integrable (density T Δ hΔ hT χ p) :=
  (QuadraticSelectedL1.integrable χ (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)).const_mul (coefficient p)

lemma density_bound (hχ : χ^2=1) (p : EisensteinAFE.CubicIndex q) :
    (∫t:ℝ,‖density T Δ hΔ hT χ p t‖)≤
      (4*Real.pi)*(‖coefficient p‖*‖rightVector T Δ hΔ hT χ p‖*‖leftVector T Δ hΔ hT χ p‖) := by
  simp only [density,norm_mul,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (QuadraticSelectedL1.integral_norm_le χ hχ
    (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)) (norm_nonneg _)).trans_eq (by ring)

/-- Quantitative bounds on the actual NEWshort vectors prove L1 summability with no majorant premise. -/
lemma density_norm_sum (hχ : χ^2=1) : Summable (fun p => ∫t:ℝ,‖density T Δ hΔ hT χ p t‖) :=
  Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (density_bound T Δ hΔ hT χ hχ) ((norm_criterion T Δ hΔ hT χ).mul_left (4*Real.pi))

lemma density_integral_sum (hχ : χ^2=1) : Summable (fun p => ‖∫t:ℝ,density T Δ hΔ hT χ p t‖) :=
  (density_norm_sum T Δ hΔ hT χ hχ).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_integral_le_integral_norm _)

/-- The genuine quadratic selected arithmetic series converges absolutely almost everywhere. -/
lemma ae_density_norm (hχ : χ^2=1) : ∀ᵐt:ℝ,Summable (fun p => ‖density T Δ hΔ hT χ p t‖) :=
  L1SeriesInterchange.ae_summable_norm _ (density_integrable T Δ hΔ hT χ) (density_norm_sum T Δ hΔ hT χ hχ)

/-- The actual sum of absolute densities is integrable, including for modulus one. -/
lemma integrable_density_norm_sum (hχ : χ^2=1) : Integrable (fun t:ℝ => ∑'p,‖density T Δ hΔ hT χ p t‖) :=
  L1SeriesInterchange.integrable_norm_sum _ (density_integrable T Δ hΔ hT χ) (density_norm_sum T Δ hΔ hT χ hχ)

lemma integrable_density_sum (hχ : χ^2=1) : Integrable (fun t:ℝ => ∑'p,density T Δ hΔ hT χ p t) :=
  L1SeriesInterchange.integrable_sum _ (density_integrable T Δ hΔ hT χ) (density_norm_sum T Δ hΔ hT χ hχ)

/-- Exact interchange of the actual four-index quadratic selected sum and full-line integral. -/
lemma density_exchange (hχ : χ^2=1) :
    (∑'p,∫t:ℝ,density T Δ hΔ hT χ p t)=∫t:ℝ,∑'p,density T Δ hΔ hT χ p t :=
  (L1SeriesInterchange.hasSum_integral _ (density_integrable T Δ hΔ hT χ) (density_norm_sum T Δ hΔ hT χ hχ)).tsum_eq

end DirichletWeylBound.QuadraticWeightedShortAFEInterchange
