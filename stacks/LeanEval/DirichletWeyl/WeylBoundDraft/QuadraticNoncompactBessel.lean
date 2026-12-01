module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticFrickeBesselTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNoncompactSpectralIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticNoncompactBessel
open Real Complex MeasureTheory Set Filter UniversalKernelCubicBound
open CompactQuotientL2 OriginalPoincareBessel OriginalFrickeCommonBessel
open scoped Topology ComplexConjugate
variable (F : ℝ→ℂ) (hF : Continuous F)
  (hFm : Integrable (momentDensity F)) {CF : ℝ} (hCF : 0≤CF)
  (hFb : ∀r,‖F r‖≤CF*Real.exp r)
  (he : IntegrableOn (fun y:ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
  {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

include hFm hCF hFb he in
/-- The genuine positive-index Hilbert limit remains orthogonal to the actual constant form. -/
lemma inner_one_vector (hχ : χ ^ 2 = 1) (n : ℕ) (hn : 0 < n) :
    inner ℂ (QuadraticConstantVector.oneVector q)
      (OriginalNoncompactPoincare.vector χ n hn (LogSchwartzSeed.seed F)
        (LogSchwartzSeed.continuousOn hF)) = 0 := by
  have h := (tendsto_const_nhds (x := QuadraticConstantVector.oneVector q)).inner (𝕜 := ℂ)
    (OriginalNoncompactPoincare.tendsto_vector F hF hFm hCF hFb he χ n hn)
  have hz : ∀ k : ℕ, inner ℂ (QuadraticConstantVector.oneVector q)
      (OriginalNoncompactPoincare.compactVector χ n hn (LogSchwartzSeed.seed F)
        (LogSchwartzSeed.continuousOn hF) k) = 0 := by
    intro k
    unfold OriginalNoncompactPoincare.compactVector
    exact QuadraticPoincareConstant.inner_poincare χ hχ (Int.natCast_ne_zero.mpr hn.ne') _ _ _ _
  exact tendsto_nhds_unique (h.congr' (Eventually.of_forall hz)) tendsto_const_nhds

include hFm hCF hFb he in
/-- Exact selected continuous coefficient of the genuine finite twisted noncompact vector. -/
theorem standard_finite (hχ : χ^2=1) {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (hn : ∀i,0<n i) (N : ℕ) (hN : 0<N) (hnN : ∀i,n i≤N)
    (hi : ∀t:ℝ,IntegrableOn (fun y => LogSchwartzSeed.seed F y/(y:ℂ)^2*
      conj (profile (I*(t:ℂ)) 1 y)) (Ioi 0)) :
    QuadraticFrickeChannel.standardTransform χ
      (OriginalNoncompactFiniteVector.value χ s (fun i => a i*conj (χ (n i:ZMod q))) n hn
        (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)) =ᵐ[volume]
      fun t => conj (FrickeEisensteinCoefficient.prefactor χ (EisensteinCriticalDomain.criticalPoint t))*
        (OriginalFrickeCommonBessel.heckePolynomial χ s a n t*transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed F)) := by
  apply QuadraticFrickeChannel.transform_limit χ _ _
    (OriginalNoncompactFiniteVector.tendsto_twisted F hF hFm hCF hFb he χ s a n hn N hN hnN)
    (fun k t => conj (FrickeEisensteinCoefficient.prefactor χ (EisensteinCriticalDomain.criticalPoint t))*
      (OriginalFrickeCommonBessel.heckePolynomial χ s a n t*
        transform (I*(t:ℂ)) 1 (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F))))
  · intro k
    have h := QuadraticFrickeBesselTransform.standard_vector χ hχ s a n
      (fun i => PoincareBesselScaling.seed (n i) (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F)))
      (fun i => PoincareBesselScaling.continuous (n i) _
        (PositiveSeedApproximation.continuous k (LogSchwartzSeed.continuousOn hF)))
      (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (by exact_mod_cast hN))
      (fun i => PoincareBesselScaling.support_uniform (n i) N (hn i) (hnN i) _
        (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (PositiveHeightCutoff.radius_pos k).le
        (PositiveSeedApproximation.support k _)) (fun i _ => hn i)
    simpa only [OriginalFrickeCommonBessel.polynomial_eq χ s a n _ (fun i _ => hn i)] using h
  · intro t
    exact ((OriginalCompactTransformLimit.tendsto_transform (I*(t:ℂ)) 1 (hi t)).const_mul _).const_mul _

variable (hχ : χ^2=1)
  {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (hn : ∀i,0<n i)
  (N : ℕ) (hN : 0<N) (hnN : ∀i,n i≤N)
  (hi : ∀t:ℝ,IntegrableOn (fun y => LogSchwartzSeed.seed F y/(y:ℂ)^2*
    conj (profile (I*(t:ℂ)) 1 y)) (Ioi 0))

local notation "V" => OriginalNoncompactFiniteVector.value χ s (fun i => a i*conj (χ (n i:ZMod q)))
  n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)

include hFm hCF hFb he hi hN hnN hF hχ hn in
/-- The true selected transform density is the literal normalized Hecke/K density almost everywhere. -/
theorem density_norm_ae :
    (fun t:ℝ => ‖QuadraticFrickeChannel.standardTransform χ V t‖^2) =ᵐ[volume]
      fun t => ActualFrickeDensity.actualDensity χ t*weight (LogSchwartzSeed.seed F) t*
        ‖heckePolynomial χ s a n t‖^2 := by
  filter_upwards [standard_finite F hF hFm hCF hFb he χ hχ s a n hn N hN hnN hi]
    with t ht
  rw [ht,norm_mul,norm_conj,mul_pow]
  have hd := OriginalFrickeCommonBessel.density_eq χ s a n (LogSchwartzSeed.seed F) (fun i _ => hn i) t
  rw [OriginalFrickeCommonBessel.polynomial_eq χ s a n (LogSchwartzSeed.seed F) (fun i _ => hn i) t] at hd
  exact hd

include hFm hCF hFb he hi hN hnN hF hχ hn in
/-- The noncompact literal density is integrable because it is the genuine Hilbert channel density. -/
theorem integrable_density :
    Integrable (fun t:ℝ => ActualFrickeDensity.actualDensity χ t*weight (LogSchwartzSeed.seed F) t*
      ‖heckePolynomial χ s a n t‖^2) :=
  (QuadraticFrickeChannel.integrable_norm_sq χ V).congr
    (density_norm_ae F hF hFm hCF hFb he χ hχ s a n hn N hN hnN hi)

include hFm hCF hFb he hi hN hnN hF hχ hn in
/-- The genuine quadratic selected density is bounded by four pi times the exact original full geometry. -/
theorem bessel :
    (∫ t:ℝ, ActualFrickeDensity.actualDensity χ t * weight (LogSchwartzSeed.seed F) t *
      ‖heckePolynomial χ s a n t‖^2) ≤
      4 * Real.pi * OriginalNoncompactFiniteVector.geometry χ s
        (fun i => a i * conj (χ (n i:ZMod q))) n (LogSchwartzSeed.seed F) := by
  rw [← integral_congr_ae (density_norm_ae F hF hFm hCF hFb he χ hχ s a n hn N hN hnN hi)]
  have h := QuadraticFrickeChannel.integral_norm_sq_le χ hχ V
  rwa [OriginalNoncompactFiniteVector.norm_sq_eq F hF hFm hCF hFb he χ s
    (fun i => a i * conj (χ (n i:ZMod q))) n hn] at h

end DirichletWeylBound.QuadraticNoncompactBessel
