module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMixedStationary
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhResidualPhase

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
namespace DirichletWeylBound.AdmissibleShortSinhResidualPhase
open TriplePhaseStationaryIntegral

/-- This moving chart is used only off the genuine sinh resonance v=0. -/
def moving (b : Fin 3→ℝ) (v : ℝ) : Fin 3→ℝ := fun i=>b i/Real.sinh v

/-- MINUS arithmetic cancellation multiplies by the cubic factor, the opposite of PLUS. -/
lemma cubic_compensation (s X : ℝ) {v : ℝ} (hv : v≠0) (b : Fin 3→ℝ) :
    cubicFactor s X b*cubicFactor s (X*Real.sinh v) (moving b v)=
      SinhResidualPhase.factor (X*s*(b 0*b 1*b 2)) v := by
  unfold cubicFactor SinhResidualPhase.factor SinhResidualPhase.shape moving
  rw [←Complex.exp_add]
  congr 1
  push_cast
  have hs : (Real.sinh v:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr hv)
  field_simp
  ring

lemma original_integral (s X : ℝ) {v : ℝ} (hv : v≠0) (b : Fin 3→ℝ)
    (f : TriplePhaseGeometry.Vector→ℂ) :
    TriplePhaseIntegral.integral s (X*Real.sinh v) 1 (fun i=>s*X*b i) f=
      TriplePhaseStationaryIntegral.integral s (X*Real.sinh v) (moving b v) f := by
  unfold TriplePhaseIntegral.integral TriplePhaseStationaryIntegral.integral
  apply integral_congr_ae
  filter_upwards [] with z
  rw [mul_comm (f z)]
  congr 1
  congr 1
  have hs : Complex.sinh (v:ℂ)≠0 := by
    rw [←Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr hv)
  simp only [TriplePhaseGeometry.phase,TriplePhaseGeometry.height,Fin.sum_univ_three,moving]
  push_cast
  field_simp [hs]

/-- Exact original compensated MINUS integral on the positive sinh half-line. -/
lemma actual_compensated {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T Δ Y₁ Y₂ s : ℝ) {X v : ℝ} (hX : 0<X) (hv : 0<v) (b : Fin 3→ℝ) :
    cubicFactor s X b*
      TriplePhaseIntegral.integral s (X*Real.sinh v) 1 (fun i=>s*X*b i)
        (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)=
      SinhResidualPhase.factor (X*s*(b 0*b 1*b 2)) v*
        AdmissibleShortNormalizedJets.normalized χ T Δ Y₁ Y₂ v s (moving b v)
          (Real.log (X*Real.sinh v)) := by
  rw [original_integral s X hv.ne']
  unfold AdmissibleShortNormalizedJets.normalized TriplePhaseNormalizedLogJets.normalized
  rw [Real.exp_log (mul_pos hX (Real.sinh_pos_iff.mpr hv))]
  rw [←cubic_compensation s X hv.ne' b]
  have hn : cubicFactor s (X*Real.sinh v) (moving b v)≠0 := Complex.exp_ne_zero _
  field_simp

/-- Literal retained theta summand becomes the actual compact Gaussian producer.
No claim about the omitted nearzero or complementary summands is part of this identity. -/
theorem retained_compensated {q : ℕ} (χ : DirichletCharacter ℂ q)
    {T Δ Y₁ Y₂ X v : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (hX : 0<X) (hv : 0<v) (s : ℝ) (b : Fin 3→ℝ) :
    (StationaryFrequencyCutoff.theta (moving b v):ℂ)*
      (cubicFactor s X b*TriplePhaseIntegral.integral s (X*Real.sinh v) 1 (fun i=>s*X*b i)
        (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v))=
      SinhResidualPhase.factor (X*s*(b 0*b 1*b 2)) v*
        AdmissibleShortMixedStationary.integral χ T Δ Y₁ Y₂ v s
          (Real.log (X*Real.sinh v)) (WithLp.toLp 2 (moving b v)) := by
  rw [actual_compensated χ T Δ Y₁ Y₂ s hX hv b,
    AdmissibleShortMixedStationary.integral_eq χ hΔ hDT hY₁ hY₂]
  change _=SinhResidualPhase.factor (X*s*(b 0*b 1*b 2)) v*
    ((StationaryFrequencyCutoff.theta (moving b v):ℂ)*
      AdmissibleShortNormalizedJets.normalized χ T Δ Y₁ Y₂ v s (moving b v) (Real.log (X*Real.sinh v)))
  ring

end DirichletWeylBound.AdmissibleShortSinhResidualPhase
