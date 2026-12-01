module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticWeightedShortAFESpectral
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticPositiveL1

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticWeightedShortPositiveInterchange
open Complex MeasureTheory Set CubicAFEIndex OriginalWeightedShortAFETrace
open InfiniteWeightedShortAFEConvergence QuadraticWeightedShortAFEInterchange
variable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma density_integrable (p : EisensteinAFE.CubicIndex q) :
    IntegrableOn (QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p) (Ioi (0:ℝ)) :=
  (QuadraticWeightedShortAFEInterchange.density_integrable T Δ hΔ hT χ p).integrableOn

lemma density_bound (hχ : χ^2=1) (p : EisensteinAFE.CubicIndex q) :
    (∫t in Ioi (0:ℝ),‖QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p t‖)≤
      (2*Real.pi)*(‖coefficient p‖*‖rightVector T Δ hΔ hT χ p‖*‖leftVector T Δ hΔ hT χ p‖) := by
  simp only [QuadraticWeightedShortAFEInterchange.density,norm_mul,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (QuadraticPositiveL1.integral_norm_le χ hχ
    (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)) (norm_nonneg _)).trans_eq (by ring)

/-- Genuine quadratic positive-halfline L1 norm summability with the literal factor-four coefficient. -/
lemma density_norm_sum (hχ : χ^2=1) :
    Summable (fun p => ∫t in Ioi (0:ℝ),‖QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p t‖) :=
  Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (density_bound T Δ hΔ hT χ hχ) ((norm_criterion T Δ hΔ hT χ).mul_left (2*Real.pi))

lemma density_integral_sum (hχ : χ^2=1) :
    Summable (fun p => ‖∫t in Ioi (0:ℝ),QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p t‖) :=
  (density_norm_sum T Δ hΔ hT χ hχ).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_integral_le_integral_norm _)

lemma integrable_density_norm_sum (hχ : χ^2=1) :
    IntegrableOn (fun t:ℝ => ∑'p,‖QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p t‖) (Ioi (0:ℝ)) :=
  L1SeriesInterchange.integrable_norm_sum _ (density_integrable T Δ hΔ hT χ) (density_norm_sum T Δ hΔ hT χ hχ)

lemma integrable_density_sum (hχ : χ^2=1) :
    IntegrableOn (fun t:ℝ => ∑'p,QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p t) (Ioi (0:ℝ)) :=
  L1SeriesInterchange.integrable_sum _ (density_integrable T Δ hΔ hT χ) (density_norm_sum T Δ hΔ hT χ hχ)

/-- Actual arithmetic sum and selected positive-halfline integral commute. -/
lemma density_exchange (hχ : χ^2=1) :
    (∑'p,∫t in Ioi (0:ℝ),QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p t)=
      ∫t in Ioi (0:ℝ),∑'p,QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p t :=
  (L1SeriesInterchange.hasSum_integral _ (density_integrable T Δ hΔ hT χ) (density_norm_sum T Δ hΔ hT χ hχ)).tsum_eq

lemma sixth_exchange (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    (∑'p,∫t in Ioi (0:ℝ),QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p t)=
      ∫t in Ioi (0:ℝ),InfiniteWeightedShortAFESpectral.sixth T Δ χ t := by
  rw [density_exchange T Δ hΔ hT χ hχ]
  exact integral_congr_ae ((QuadraticWeightedShortAFESpectral.density_sum_ae T Δ hΔ hT χ hprimitive hχ hne).filter_mono
    (ae_mono Measure.restrict_le_self))

end DirichletWeylBound.QuadraticWeightedShortPositiveInterchange
