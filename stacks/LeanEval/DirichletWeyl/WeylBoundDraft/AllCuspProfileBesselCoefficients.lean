module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactBesselData
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFullPositiveCompleteness

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspProfileBesselCoefficients
open Classical Complex Set MeasureTheory Filter Topology AllCuspLogPackets
open AllCuspCompactBesselData AllCuspPositiveL2Projection
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

/-- The original character twist and physical positive-cusp coefficient. -/
def value (j : SingularCusp χ) (n : ℕ) (hn : 0<n) (P : ℝ→ℂ) (t : ℝ) : ℂ :=
  if 0<t then conj (χ (n:ZMod q))*factor χ j (n:ℤ) (by exact_mod_cast hn.ne') t*P t else 0

/-- The original geometric even part, using both physical amplitudes and the same seed transform. -/
def evenValue (j : SingularCusp χ) (n : ℕ) (hn : 0<n) (P : ℝ→ℂ) (t : ℝ) : ℂ :=
  if 0<t then conj (χ (n:ZMod q))*evenFactor χ j n hn t*P t else 0

variable (F : ℝ→ℂ) (hF : Continuous F)
    (hFm : Integrable (UniversalKernelCubicBound.momentDensity F)) {C : ℝ} (hC : 0≤C)
    (hFb : ∀r,‖F r‖≤C*Real.exp r)
    (he : IntegrableOn (fun y:ℝ=>‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
    (hi : ∀t:ℝ,IntegrableOn (fun y=>LogSchwartzSeed.seed F y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile (I*(t:ℂ)) 1 y)) (Ioi 0))

include hFm hC hFb he hi in
/-- Actual original noncompact coefficients are identified through strong L2 and absolute transform limits. -/
lemma noncompact_ae (n : ℕ) (hn : 0<n) (j : SingularCusp χ) :
    (((restriction χ hχ (OriginalNoncompactPoincare.vector χ n hn
      (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF))) j).val : ℝ→ℂ)=ᵐ[volume]
      fun t=>if 0<t then factor χ j (n:ℤ) (by exact_mod_cast hn.ne') t*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed F) else 0 := by
  apply L2BoundaryIdentification.ae_eq
    (fun k=>(AllCuspNoncompactAdjoint.compactData χ hχ n hn _ (LogSchwartzSeed.continuousOn hF) k j).val) _
    (fun k t=>if 0<t then factor χ j (n:ℤ) (by exact_mod_cast hn.ne') t*
      OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F)) else 0)
  · exact coordinate_tendsto χ _ _ (AllCuspNoncompactAdjoint.tendsto_noncompact χ hχ F hF hFm hC hFb he n hn) j
  · exact fun k=>compact_ae χ hχ j n hn _ (LogSchwartzSeed.continuousOn hF) k
  · intro t
    by_cases ht : 0<t
    · simp only [ht,ite_true]
      exact (OriginalCompactTransformLimit.tendsto_transform (I*(t:ℂ)) 1 (hi t)).const_mul _
    · simpa only [ht,ite_false] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℂ)) atTop (𝓝 0))

include hFm hC hFb he hi in
lemma noncompact_even_ae (n : ℕ) (hn : 0<n) (j : SingularCusp χ) :
    (((restriction χ hχ (OriginalReflectionParity.evenPart χ
      (OriginalNoncompactPoincare.vector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)))) j).val : ℝ→ℂ)=ᵐ[volume]
      fun t=>if 0<t then evenFactor χ j n hn t*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed F) else 0 := by
  have H := OriginalNoncompactPoincare.tendsto_map F hF hFm hC hFb he χ
    ((restriction χ hχ).comp (AllCuspNoncompactAdjoint.evenOperator χ)) n hn
  simp only [ContinuousLinearMap.comp_apply,AllCuspNoncompactAdjoint.evenOperator_apply,
    ←AllCuspNoncompactAdjoint.compactEvenData_eq] at H
  apply L2BoundaryIdentification.ae_eq
    (fun k=>(AllCuspNoncompactAdjoint.compactEvenData χ hχ n hn _ (LogSchwartzSeed.continuousOn hF) k j).val) _
    (fun k t=>if 0<t then evenFactor χ j n hn t*
      OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F)) else 0)
  · exact coordinate_tendsto χ _ _ H j
  · exact fun k=>compact_even_ae χ hχ j n hn _ (LogSchwartzSeed.continuousOn hF) k
  · intro t
    by_cases ht : 0<t
    · simp only [ht,ite_true]
      exact (OriginalCompactTransformLimit.tendsto_transform (I*(t:ℂ)) 1 (hi t)).const_mul _
    · simpa only [ht,ite_false] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℂ)) atTop (𝓝 0))

include hFm hC hFb he hi in
/-- All actual full-positive original profile coefficients, retaining conjugate chi(n). -/
lemma profile_ae (n : ℕ) (hn : 0<n) (j : SingularCusp χ) :
    (((AllCuspAFEProjection.coefficients χ hχ (OriginalProfileCoefficients.vector χ n hn F hF)) j).val : ℝ→ℂ)=ᵐ[volume]
      value χ j n hn (fun t=>OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed F)) := by
  rw [AllCuspFullPositiveCompleteness.coefficients_eq,OriginalProfileCoefficients.vector,map_smul]
  have H := smul_ae χ (conj (χ (n:ZMod q))) _ j _ (noncompact_ae χ hχ F hF hFm hC hFb he hi n hn j)
  filter_upwards [H] with t ht
  rw [ht]
  by_cases hp : 0<t <;> simp only [value,hp,ite_true,ite_false,mul_zero,mul_assoc]

include hFm hC hFb he hi in
lemma profile_even_ae (n : ℕ) (hn : 0<n) (j : SingularCusp χ) :
    (((AllCuspAFEProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ
      (OriginalProfileCoefficients.vector χ n hn F hF))) j).val : ℝ→ℂ)=ᵐ[volume]
      evenValue χ j n hn (fun t=>OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed F)) := by
  rw [AllCuspFullPositiveCompleteness.coefficients_eq,←AllCuspNoncompactAdjoint.evenOperator_apply,
    OriginalProfileCoefficients.vector,map_smul,map_smul,AllCuspNoncompactAdjoint.evenOperator_apply]
  have H := smul_ae χ (conj (χ (n:ZMod q))) _ j _ (noncompact_even_ae χ hχ F hF hFm hC hFb he hi n hn j)
  filter_upwards [H] with t ht
  rw [ht]
  by_cases hp : 0<t <;> simp only [evenValue,hp,ite_true,ite_false,mul_zero,mul_assoc]

end DirichletWeylBound.AllCuspProfileBesselCoefficients
