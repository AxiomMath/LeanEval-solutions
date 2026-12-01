module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticParabolicAdjoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalProfileCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalReflectionParity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticNoncompactAdjoint
open Classical Complex Set MeasureTheory Filter Topology CompactQuotientL2 AllCuspLogPackets
open AllCuspQuadraticProjection
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

/-- Explicit compact column-integral data for the very same vertical cutoffs used by the original vector. -/
def compactData (n : ℕ) (hn : 0<n) (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (k : ℕ) :
    AllCuspPositiveL2Data.H χ :=
  AllCuspQuadraticParabolicAdjoint.data χ hχ (n:ℤ)
    (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation k φ))
    (PoincareBesselScaling.continuous n _ (PositiveSeedApproximation.continuous k hφ))
    (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (by exact_mod_cast hn))
    (PoincareBesselScaling.support n hn _ (PositiveSeedApproximation.support k φ))

lemma compactData_eq (n : ℕ) (hn : 0<n) (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (k : ℕ) :
    compactData χ hχ n hn φ hφ k=
      restriction χ hχ (OriginalNoncompactPoincare.compactVector χ n hn φ hφ k) :=
  AllCuspQuadraticParabolicAdjoint.data_eq χ hχ _ _ _ _ _

/-- The original even projection as a bounded map, with its literal geometric reflection. -/
def evenOperator : DomainL2 q→L[ℂ] DomainL2 q :=
  (1/2:ℂ) • (ContinuousLinearMap.id ℂ (DomainL2 q)+OriginalReflection.operator χ)

omit [NeZero q] in
lemma evenOperator_apply (F : DomainL2 q) :
    evenOperator χ F=OriginalReflectionParity.evenPart χ F := rfl

/-- The negative-frequency column integral is required by the actual geometric even part. -/
def compactEvenData (n : ℕ) (hn : 0<n) (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (k : ℕ) :
    AllCuspPositiveL2Data.H χ :=
  (1/2:ℂ) • (compactData χ hχ n hn φ hφ k+
    AllCuspQuadraticParabolicAdjoint.data χ hχ (-(n:ℤ))
      (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation k φ))
      (PoincareBesselScaling.continuous n _ (PositiveSeedApproximation.continuous k hφ))
      (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (by exact_mod_cast hn))
      (PoincareBesselScaling.support n hn _ (PositiveSeedApproximation.support k φ)))

lemma compactEvenData_eq (n : ℕ) (hn : 0<n) (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (k : ℕ) :
    compactEvenData χ hχ n hn φ hφ k=restriction χ hχ
      (OriginalReflectionParity.evenPart χ (OriginalNoncompactPoincare.compactVector χ n hn φ hφ k)) := by
  simp only [compactEvenData,compactData_eq,AllCuspQuadraticParabolicAdjoint.data_eq,
    OriginalReflectionParity.evenPart,map_smul,map_add,OriginalNoncompactPoincare.compactVector,
    OriginalPoincareReflection.operator_value]

variable (F : ℝ→ℂ) (hF : Continuous F)
    (hFm : Integrable (UniversalKernelCubicBound.momentDensity F)) {C : ℝ} (hC : 0≤C)
    (hFb : ∀r,‖F r‖≤C*Real.exp r)
    (he : IntegrableOn (fun y:ℝ=>‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))

include hFm hC hFb he in
lemma tendsto_noncompact (n : ℕ) (hn : 0<n) :
    Tendsto (fun k=>compactData χ hχ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF) k) atTop
      (𝓝 (restriction χ hχ (OriginalNoncompactPoincare.vector χ n hn
        (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)))) := by
  simp_rw [compactData_eq]
  exact OriginalNoncompactPoincare.tendsto_map F hF hFm hC hFb he χ (restriction χ hχ) n hn

include hFm hC hFb he in
/-- Strong L2 convergence of explicit cusp-column integrals to the literal original profile adjoint;
its Fricke twist remains conjugate chi(n). -/
lemma tendsto_profile (n : ℕ) (hn : 0<n) :
    Tendsto (fun k=>conj (χ (n:ZMod q)) •
      compactData χ hχ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF) k) atTop
      (𝓝 (restriction χ hχ (OriginalProfileCoefficients.vector χ n hn F hF))) := by
  simpa only [OriginalProfileCoefficients.vector,map_smul] using
    (tendsto_noncompact χ hχ F hF hFm hC hFb he n hn).const_smul (conj (χ (n:ZMod q)))

include hFm hC hFb he in
lemma tendsto_even_profile (n : ℕ) (hn : 0<n) :
    Tendsto (fun k=>conj (χ (n:ZMod q)) •
      compactEvenData χ hχ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF) k) atTop
      (𝓝 (restriction χ hχ (OriginalReflectionParity.evenPart χ
        (OriginalProfileCoefficients.vector χ n hn F hF)))) := by
  have H := OriginalNoncompactPoincare.tendsto_map F hF hFm hC hFb he χ
    ((restriction χ hχ).comp (evenOperator χ)) n hn
  have Hs := H.const_smul (conj (χ (n:ZMod q)))
  simpa only [ContinuousLinearMap.comp_apply,evenOperator_apply,compactEvenData_eq,
    OriginalProfileCoefficients.vector,OriginalReflectionParity.evenPart,map_smul,
    map_add,smul_add,smul_smul,mul_comm] using Hs

end DirichletWeylBound.AllCuspQuadraticNoncompactAdjoint
