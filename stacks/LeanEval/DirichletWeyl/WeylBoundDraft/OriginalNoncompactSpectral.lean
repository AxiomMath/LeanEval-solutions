module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNoncompactFiniteVector
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCompactTransformLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalNoncompactSpectral
open Real Complex MeasureTheory Set Filter UniversalKernelCubicBound
open CompactQuotientL2 OriginalNoncompactPoincare OriginalPoincareBessel
open scoped Topology ComplexConjugate

variable (F : ℝ→ℂ) (hF : Continuous F)
  (hFm : Integrable (momentDensity F)) {CF : ℝ} (hCF : 0≤CF)
  (hFb : ∀r,‖F r‖≤CF*Real.exp r)
  (he : IntegrableOn (fun y:ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
  {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

include hFm hCF hFb he in
/-- Every genuine original Fourier-mode pairing passes to the true Hilbert limit. -/
theorem inner_eq_transform (n : ℕ) (hn : 0<n) (u : DomainL2 q) (ν ρ : ℂ)
    (hρ : CuspFourierMode.mode χ u 1 (n:ℤ) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun y => ρ*profile ν (n:ℤ) y))
    (hi : IntegrableOn (fun y => LogSchwartzSeed.seed F y/(y:ℂ)^2*conj (profile ν 1 y)) (Ioi 0)) :
    inner ℂ u (vector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)) =
      conj ρ*transform ν 1 (LogSchwartzSeed.seed F) := by
  have ht := (tendsto_const_nhds (x:=u)).inner (𝕜:=ℂ)
    (tendsto_vector F hF hFm hCF hFb he χ n hn)
  have heq (k : ℕ) : inner ℂ u
      (compactVector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF) k) =
      conj ρ*transform ν 1 (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F)) := by
    rw [compactVector,OriginalPoincareBessel.inner_eq_transform χ u ν (n:ℤ) ρ hρ,
      PoincareBesselScaling.transform_eq ν n hn]
  simp_rw [heq] at ht
  exact tendsto_nhds_unique ht ((OriginalCompactTransformLimit.tendsto_transform ν 1 hi).const_mul (conj ρ))

include hFm hCF hFb he in
/-- Actual original Laplace eigenvectors have their true K coefficients against every positive-index limit. -/
theorem eigenvector_coefficients
    (u : AutomorphicLaplacian.Domain (EffectiveNebentypus.character χ) (EffectiveNebentypus.norm_character χ))
    (lam : ℝ)
    (hu : AutomorphicLaplacian.laplacian (EffectiveNebentypus.character χ)
      (EffectiveNebentypus.norm_character χ) u=(lam:ℂ) • u.val)
    (ν : ℂ) (hν : ν^2=1/4-(lam:ℂ))
    (hi : IntegrableOn (fun y => LogSchwartzSeed.seed F y/(y:ℂ)^2*conj (profile ν 1 y)) (Ioi 0)) :
    ∃ρ:ℤ→ℂ, ∀n:ℕ, ∀hn:0<n,
      inner ℂ u.val (vector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)) =
        conj (ρ (n:ℤ))*transform ν 1 (LogSchwartzSeed.seed F) := by
  obtain ⟨ρ,hρ⟩ := OriginalPoincareBessel.exists_coefficients χ u lam hu ν hν
  refine ⟨ρ,fun n hn => ?_⟩
  exact inner_eq_transform F hF hFm hCF hFb he χ n hn u.val ν (ρ (n:ℤ))
    (hρ (n:ℤ) (by exact_mod_cast hn.ne')) hi

/-- Strong original-Hilbert convergence identifies a pointwise limit of the actual selected transform.
The proof uses a genuine almost-everywhere convergent L2 subsequence. -/
theorem fricke_transform_limit (hχ : χ^2≠1) (u : ℕ→DomainL2 q) (v : DomainL2 q)
    (hu : Tendsto u atTop (𝓝 v)) (g : ℕ→ℝ→ℂ) (f : ℝ→ℂ)
    (hg : ∀k,OriginalFrickeChannel.standardTransform χ hχ (u k) =ᵐ[volume] g k)
    (hf : ∀t,Tendsto (fun k => g k t) atTop (𝓝 (f t))) :
    OriginalFrickeChannel.standardTransform χ hχ v =ᵐ[volume] f := by
  let T : DomainL2 q →L[ℂ] ScalarFourierResolvent.H :=
    (OriginalChannelProjection.channelTransform (χ⁻¹)
      (OriginalFrickeChannel.inverse_nonquadratic χ hχ)).comp (OriginalFricke.operator χ)
  have ht := T.continuous.continuousAt.tendsto.comp hu
  obtain ⟨ns,hns,hseq⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hseq' := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero OriginalChannelStandardDensity.two_pi_pos.ne')).ae hseq
  have hal : ∀ᵐ t:ℝ,∀k:ℕ,OriginalFrickeChannel.standardTransform χ hχ (u k) t=g k t :=
    ae_all_iff.mpr hg
  filter_upwards [hseq',hal] with t ht hal
  have htt : Tendsto (fun k => OriginalFrickeChannel.standardTransform χ hχ (u (ns k)) t) atTop
      (𝓝 (OriginalFrickeChannel.standardTransform χ hχ v t)) := by
    simpa only [T,Function.comp_apply,ContinuousLinearMap.comp_apply,OriginalFrickeChannel.standardTransform,
      OriginalChannelStandardDensity.standardTransform,smul_eq_mul,div_eq_mul_inv,mul_comm] using ht
  apply tendsto_nhds_unique htt
  exact ((hf t).comp hns.tendsto_atTop).congr' (Eventually.of_forall fun k => (hal (ns k)).symm)

include hFm hCF hFb he in
/-- Exact selected continuous coefficient of the genuine finite twisted noncompact vector. -/
theorem standard_finite (hχ : χ^2≠1) {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (hn : ∀i,0<n i) (N : ℕ) (hN : 0<N) (hnN : ∀i,n i≤N)
    (hi : ∀t:ℝ,IntegrableOn (fun y => LogSchwartzSeed.seed F y/(y:ℂ)^2*
      conj (profile (I*(t:ℂ)) 1 y)) (Ioi 0)) :
    OriginalFrickeChannel.standardTransform χ hχ
      (OriginalNoncompactFiniteVector.value χ s (fun i => a i*conj (χ (n i:ZMod q))) n hn
        (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)) =ᵐ[volume]
      fun t => conj (FrickeEisensteinCoefficient.prefactor χ (EisensteinCriticalDomain.criticalPoint t))*
        (OriginalFrickeCommonBessel.heckePolynomial χ s a n t*transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed F)) := by
  apply fricke_transform_limit χ hχ _ _
    (OriginalNoncompactFiniteVector.tendsto_twisted F hF hFm hCF hFb he χ s a n hn N hN hnN)
    (fun k t => conj (FrickeEisensteinCoefficient.prefactor χ (EisensteinCriticalDomain.criticalPoint t))*
      (OriginalFrickeCommonBessel.heckePolynomial χ s a n t*
        transform (I*(t:ℂ)) 1 (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F))))
  · intro k
    have h := OriginalFrickeFiniteBessel.standard_vector χ hχ s a n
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

end DirichletWeylBound.OriginalNoncompactSpectral
