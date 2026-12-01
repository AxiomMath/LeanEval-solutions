module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticNoncompactBessel
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalProfileCoefficients

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticProfileCoefficients
open Complex MeasureTheory Set UniversalKernelCubicBound OriginalProfileCoefficients
open scoped ComplexConjugate

variable (F : ℝ→ℂ) (hF : Continuous F) (hFm : Integrable (momentDensity F))
  {CF : ℝ} (hCF : 0≤CF) (hFb : ∀r,‖F r‖≤CF*Real.exp r)
  (he : IntegrableOn (fun y : ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
  {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

include hFm hCF hFb he hχ
/-- Actual quadratic selected coefficient of a freely chosen noncompact profile, at literal minus t. -/
lemma standard_ae (n : ℕ) (hn : 0<n)
    (hi : ∀t:ℝ,IntegrableOn (fun y => LogSchwartzSeed.seed F y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile (I*(t:ℂ)) 1 y)) (Ioi 0)) :
    QuadraticFrickeChannel.standardTransform χ (vector χ n hn F hF) =ᵐ[volume]
      fun t => conj (FrickeEisensteinCoefficient.prefactor χ (EisensteinCriticalDomain.criticalPoint t))*
        (conj (EisensteinHecke.coefficient q χ (-t) n)*
          OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed F)) := by
  have H := QuadraticNoncompactBessel.standard_finite F hF hFm hCF hFb he χ hχ
    ({()}:Finset Unit) (fun _ => 1) (fun _ => n) (fun _ => hn) n hn (fun _ => le_rfl) hi
  simpa only [OriginalNoncompactFiniteVector.value,OriginalFrickeCommonBessel.heckePolynomial,
    Finset.sum_singleton,one_mul,vector] using H

/-- The exact character-twisted original vector is orthogonal to the genuine constant class. -/
lemma inner_one (n : ℕ) (hn : 0<n) :
    inner ℂ (QuadraticConstantVector.oneVector q) (vector χ n hn F hF)=0 := by
  rw [vector,inner_smul_right,QuadraticNoncompactBessel.inner_one_vector F hF hFm hCF hFb he χ hχ n hn,mul_zero]

/-- The genuine normalized constant projection vanishes on the positive-frequency profile vector. -/
lemma projection_zero (n : ℕ) (hn : 0<n) :
    QuadraticConstantProjection.projection q (vector χ n hn F hF)=0 := by
  rw [QuadraticConstantProjection.projection,NormalizedConstantProjection.projection_apply,
    inner_one F hF hFm hCF hFb he χ hχ n hn,zero_div,zero_smul]

end DirichletWeylBound.QuadraticProfileCoefficients
