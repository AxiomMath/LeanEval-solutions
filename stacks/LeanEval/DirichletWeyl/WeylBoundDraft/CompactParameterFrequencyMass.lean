module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
namespace DirichletWeylBound.CompactParameterFrequencyMass

/-- Uniform frequency mass and actual compact parameter support give genuine joint integrability
and mass, for arbitrary normed-space-valued data. -/
theorem bound {H E : Type*}[NormedAddCommGroup H][MeasurableSpace H][BorelSpace H]
    [SecondCountableTopology H][NormedAddCommGroup E](μ : Measure H)[IsFiniteMeasureOnCompacts μ][SFinite μ]
    {D : H×ℝ→E}(hD : Continuous D){K : Set H}(hK : IsCompact K){A : ℝ}(_hA : 0≤A)
    (hz : ∀z y,z∉K → D (z,y)=0)
    (hi : ∀z,Integrable (fun y : ℝ=>D (z,y)))
    (hm : ∀z,(∫y : ℝ,‖D (z,y)‖)≤A) :
    Integrable D (μ.prod volume) ∧
      (∫p : H×ℝ,‖D p‖ ∂(μ.prod volume))≤(μ K).toReal*A := by
  let B : H→ℝ := K.indicator (fun _=>A)
  have hBi : Integrable B μ := (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have hmeas : AEStronglyMeasurable D (μ.prod volume) := hD.aestronglyMeasurable
  have hp (z : H) : (∫y : ℝ,‖D (z,y)‖)≤B z := by
    by_cases hzk : z∈K
    · simpa only [B,indicator_of_mem hzk] using hm z
    · simp only [B,indicator_of_notMem hzk,hz z _ hzk,norm_zero,integral_zero,le_refl]
  have houter : Integrable (fun z=>∫y : ℝ,‖D (z,y)‖) μ :=
    hBi.mono' hmeas.norm.integral_prod_right' (Eventually.of_forall (fun z=>by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))]
      exact hp z))
  have hj : Integrable D (μ.prod volume) := (integrable_prod_iff hmeas).mpr ⟨Eventually.of_forall hi,houter⟩
  refine ⟨hj,?_⟩
  calc
    _ = ∫z,(∫y : ℝ,‖D (z,y)‖) ∂μ := integral_prod _ hj.norm
    _ ≤ ∫z,B z ∂μ := integral_mono houter hBi hp
    _ = _ := by rw [integral_indicator hK.measurableSet,setIntegral_const,smul_eq_mul];rfl

end DirichletWeylBound.CompactParameterFrequencyMass
