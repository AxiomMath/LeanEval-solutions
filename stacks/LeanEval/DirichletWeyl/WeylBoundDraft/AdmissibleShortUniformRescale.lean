module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortDyadicWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortUniformRescale
open Complex MeasureTheory Set CoupledPoissonWeight CoupledPoissonDomination
open DyadicPoisson DyadicRescale NormalizedMinusEstimate RescaledMinusJets
open scoped ContDiff FourierTransform

lemma weight_scale {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ)
    (n : DyadicSeries.Scale) (b : Bool) (u : Space) :
    AdmissibleShortDyadicWeight.weight χ T Δ d c n b (scale n u) =
      (Real.sqrt (volumeScale n) : ℂ)⁻¹ * AdmissibleShortUniformIntegral.unit χ T Δ
        (firstScale q n) (secondScale q d n) (argumentScale n c) b u := by
  simp only [AdmissibleShortDyadicWeight.weight,AdmissibleShortCompactWeight.integrated,AdmissibleShortUniformIntegral.unit]
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [AdmissibleShortCompactWeight.integrand,CompactCoupledWeight.spatial,
    normalized_cutoff_scale,amplitude,afePair,firstVariable_scale,secondVariable_scale,besselArgument_scale,
    AdmissibleShortUniformIntegral.integrand,ShortUniformSpatial.spatial]
  by_cases hu : profile u = 0
  · simp [hu]
  · simp only [first,second,bessel,coord_eq hu,div_eq_mul_inv]
    rw [show 4*Real.pi*argumentScale n c*Real.sqrt (u 0*u 1*u 2) =
      argumentScale n c*(4*Real.pi*Real.sqrt (u 0*u 1*u 2)) by ring]
    push_cast
    simp only [AdmissibleShortDyadicWeight.kernel,ShortDyadicWeight.kernel]
    ring

lemma unit_support {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X : ℝ) (b : Bool) :
    Function.support (AdmissibleShortUniformIntegral.unit χ T Δ Y₁ Y₂ X b) ⊆ tsupport profile := by
  intro u hu
  apply subset_closure
  intro hz
  apply hu
  simp only [AdmissibleShortUniformIntegral.unit,AdmissibleShortUniformIntegral.integrand,ShortUniformSpatial.spatial,
    hz,Complex.ofReal_zero,zero_mul,mul_zero,integral_zero]

lemma compact_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X : ℝ) (b : Bool) :
    HasCompactSupport (AdmissibleShortUniformIntegral.unit χ T Δ Y₁ Y₂ X b) :=
  compact_profile.of_isClosed_subset isClosed_closure
    (closure_minimal (unit_support χ T Δ Y₁ Y₂ X b) isClosed_closure)

lemma scales_one (n : DyadicSeries.Scale) (i : Fin 3) : 1 ≤ scales n i := by
  exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

lemma sqrt_volume_one (n : DyadicSeries.Scale) : 1 ≤ Real.sqrt (volumeScale n) := by
  have h0 := (scales_pos n 0).le
  have h1 := (scales_pos n 1).le
  have h2 := (scales_pos n 2).le
  rw [Real.le_sqrt zero_le_one (volumeScale_pos n).le]
  calc
    (1:ℝ)^2 = 1*1*1 := by norm_num
    _ ≤ volumeScale n := by unfold volumeScale; gcongr <;> exact scales_one n _

end DirichletWeylBound.AdmissibleShortUniformRescale
