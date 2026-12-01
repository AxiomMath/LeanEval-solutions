module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticWeightedShortAFEVector
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticSelectedL1
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalWeightedShortAFETrace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticWeightedShortAFETrace
open Complex MeasureTheory Set CubicAFEIndex OriginalWeightedShortAFETrace
open scoped ComplexConjugate
variable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma density_ae (hχ : χ^2=1) (p : EisensteinAFE.CubicIndex q) :
    QuadraticSelectedL1.density χ (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)=ᵐ[volume]
      WeightedShortCubicNormalization.continuousProduct T Δ χ p := by
  have hr := QuadraticWeightedShortAFEVector.standard_ae T Δ hΔ hT χ hχ 1 (by norm_num) (firstArgument p)
    (firstArgument_pos p) (right p) (right_pos p)
  have hl := QuadraticWeightedShortAFEVector.standard_ae T Δ hΔ hT χ hχ 2 (by norm_num) (secondArgument p)
    (secondArgument_pos p) (left p) (left_pos p)
  filter_upwards [hr,hl] with t ht hu
  unfold QuadraticSelectedL1.density rightVector leftVector
  rw [ht,hu,RCLike.inner_apply]
  rw [BilinearCoefficientAlgebra.common_factor,norm_conj]
  simp only [map_mul,starRingEnd_self_apply]
  calc
    _ = (‖FrickeEisensteinCoefficient.prefactor χ (EisensteinCriticalDomain.criticalPoint t)‖^2:ℝ)*
        (AFEWeightedShortPacket.packet T Δ χ 1 (firstArgument p) t*
          conj (AFEWeightedShortPacket.packet T Δ χ 2 (secondArgument p) t))*
        conj (EisensteinHecke.coefficient q χ (-t) (right p))*
        EisensteinHecke.coefficient q χ (-t) (left p) := by ring
    _ = _ := by
      rw [AFEWeightedShortPacket.product T Δ χ 1 2 (secondArgument_pos p)]
      unfold WeightedShortCubicNormalization.continuousProduct ActualFrickeDensity.actualDensity
      rw [Complex.ofReal_div]
      ring

include hΔ hT in
lemma integrable_continuous (hχ : χ^2=1) (p : EisensteinAFE.CubicIndex q) :
    Integrable (WeightedShortCubicNormalization.continuousProduct T Δ χ p) :=
  (QuadraticSelectedL1.integrable χ (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)).congr
    (density_ae T Δ hΔ hT χ hχ p)

/-- Literal weighted quadratic selected density has the true four-pi norm-product bound. -/
lemma integral_norm_le (hχ : χ^2=1) (p : EisensteinAFE.CubicIndex q) :
    (∫t : ℝ,‖WeightedShortCubicNormalization.continuousProduct T Δ χ p t‖)≤
      (4*Real.pi)*(‖rightVector T Δ hΔ hT χ p‖*‖leftVector T Δ hΔ hT χ p‖) := by
  have H := integral_congr_ae ((density_ae T Δ hΔ hT χ hχ p).fun_comp (fun z : ℂ => ‖z‖))
  dsimp only [Function.comp_def] at H
  rw [←H]
  exact QuadraticSelectedL1.integral_norm_le χ hχ _ _

lemma inner_one_right (hχ : χ^2=1) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (QuadraticConstantVector.oneVector q) (rightVector T Δ hΔ hT χ p)=0 :=
  QuadraticWeightedShortAFEVector.inner_one T Δ hΔ hT χ hχ 1 (by norm_num) (firstArgument p)
    (firstArgument_pos p) (right p) (right_pos p)

lemma inner_one_left (hχ : χ^2=1) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (QuadraticConstantVector.oneVector q) (leftVector T Δ hΔ hT χ p)=0 :=
  QuadraticWeightedShortAFEVector.inner_one T Δ hΔ hT χ hχ 2 (by norm_num) (secondArgument p)
    (secondArgument_pos p) (left p) (left_pos p)

end DirichletWeylBound.QuadraticWeightedShortAFETrace
