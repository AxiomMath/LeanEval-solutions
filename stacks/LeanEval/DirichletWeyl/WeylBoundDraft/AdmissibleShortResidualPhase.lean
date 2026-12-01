module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMixedStationary
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshResidualPhase

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
namespace DirichletWeylBound.AdmissibleShortResidualPhase
open TriplePhaseStationaryIntegral

/-- The actual v-dependent stationary frequency parameters. -/
def moving (b : Fin 3 → ℝ) (v : ℝ) : Fin 3 → ℝ := fun i => b i/Real.cosh v

lemma cubic_compensation (s X v : ℝ) (b : Fin 3 → ℝ) :
    (cubicFactor s X b)⁻¹ * cubicFactor s (X*Real.cosh v) (moving b v) =
      CoshResidualPhase.factor (X*s*(b 0*b 1*b 2)) v := by
  unfold cubicFactor CoshResidualPhase.factor CoshResidualPhase.shape moving
  rw [← Complex.exp_neg,← Complex.exp_add]
  congr 1
  push_cast
  have hc : (Real.cosh v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos v).ne'
  field_simp
  ring

/-- Exact conversion of the original unit-box Fourier integral at the moving stationary point. -/
lemma original_integral (s X v : ℝ) (b : Fin 3 → ℝ)
    (f : TriplePhaseGeometry.Vector → ℂ) :
    TriplePhaseIntegral.integral s (X*Real.cosh v) 1 (fun i => s*X*b i) f =
      TriplePhaseStationaryIntegral.integral s (X*Real.cosh v) (moving b v) f := by
  unfold TriplePhaseIntegral.integral TriplePhaseStationaryIntegral.integral
  apply integral_congr_ae
  filter_upwards [] with z
  rw [mul_comm (f z)]
  congr 1
  congr 1
  have hc : Complex.cosh (v : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos v).ne'
  simp only [TriplePhaseGeometry.phase,TriplePhaseGeometry.height,Fin.sum_univ_three,moving]
  push_cast
  field_simp [hc]

/-- Literal cancellation of the arithmetic cubic phase, retaining the exact residual cosh phase. -/
theorem actual_compensated {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T Δ Y₁ Y₂ v s : ℝ) {X : ℝ} (hX : 0 < X) (b : Fin 3 → ℝ) :
    (cubicFactor s X b)⁻¹ *
      TriplePhaseIntegral.integral s (X*Real.cosh v) 1 (fun i => s*X*b i)
        (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) =
      CoshResidualPhase.factor (X*s*(b 0*b 1*b 2)) v *
        AdmissibleShortNormalizedJets.normalized χ T Δ Y₁ Y₂ v s (moving b v)
          (Real.log (X*Real.cosh v)) := by
  rw [original_integral]
  unfold AdmissibleShortNormalizedJets.normalized TriplePhaseNormalizedLogJets.normalized
  rw [Real.exp_log (mul_pos hX (Real.cosh_pos v))]
  rw [← cubic_compensation s X v b]
  have hn : cubicFactor s (X*Real.cosh v) (moving b v) ≠ 0 := Complex.exp_ne_zero _
  field_simp

end DirichletWeylBound.AdmissibleShortResidualPhase
