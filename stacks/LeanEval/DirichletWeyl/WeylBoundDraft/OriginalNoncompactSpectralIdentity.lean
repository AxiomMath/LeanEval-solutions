module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNoncompactSpectral
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeChannelParseval

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalNoncompactSpectralIdentity
open Real Complex MeasureTheory Set Filter UniversalKernelCubicBound
open CompactQuotientL2 OriginalPoincareBessel OriginalFrickeCommonBessel
open scoped Topology ComplexConjugate

variable (F : ℝ→ℂ) (hF : Continuous F)
  (hFm : Integrable (momentDensity F)) {CF : ℝ} (hCF : 0≤CF)
  (hFb : ∀r,‖F r‖≤CF*Real.exp r)
  (he : IntegrableOn (fun y:ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
  {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
  {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (hn : ∀i,0<n i)
  (N : ℕ) (hN : 0<N) (hnN : ∀i,n i≤N)
  (hi : ∀t:ℝ,IntegrableOn (fun y => LogSchwartzSeed.seed F y/(y:ℂ)^2*
    conj (profile (I*(t:ℂ)) 1 y)) (Ioi 0))

local notation "V" => OriginalNoncompactFiniteVector.value χ s (fun i => a i*conj (χ (n i:ZMod q)))
  n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)

include hFm hCF hFb he hi hN hnN hF hχ hn in
/-- The true selected transform density is the literal normalized Hecke/K density almost everywhere. -/
theorem density_norm_ae :
    (fun t:ℝ => ‖OriginalFrickeChannel.standardTransform χ hχ V t‖^2) =ᵐ[volume]
      fun t => ActualFrickeDensity.actualDensity χ t*weight (LogSchwartzSeed.seed F) t*
        ‖heckePolynomial χ s a n t‖^2 := by
  filter_upwards [OriginalNoncompactSpectral.standard_finite F hF hFm hCF hFb he χ hχ s a n hn N hN hnN hi]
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
  (OriginalFrickeChannel.integrable_norm_sq χ hχ V).congr
    (density_norm_ae F hF hFm hCF hFb he χ hχ s a n hn N hN hnN hi)

include hFm hCF hFb he hi hN hnN hF hχ hn in
/-- Exact selected projection norm for the true noncompact vector. -/
theorem projected_norm_sq :
    ‖OriginalFrickeChannel.projection χ hχ V‖^2 =
      (2*Real.pi)⁻¹*(∫t:ℝ,ActualFrickeDensity.actualDensity χ t*weight (LogSchwartzSeed.seed F) t*
        ‖heckePolynomial χ s a n t‖^2) := by
  rw [OriginalFrickeChannel.integral_norm_sq]
  congr 1
  exact integral_congr_ae (density_norm_ae F hF hFm hCF hFb he χ hχ s a n hn N hN hnN hi)

include hFm hCF hFb he hi hN hnN hF hχ hn in
/-- Exact cusp-plus-selected-channel formula for the full infinite geometric expression.
The genuine remaining orthogonal squared norm is retained. -/
theorem norm_sq_identity {ι : Type*} (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) :
    OriginalNoncompactFiniteVector.geometry χ s (fun i => a i*conj (χ (n i:ZMod q))) n (LogSchwartzSeed.seed F) =
      (∑'j,‖OriginalPoincareParseval.coefficient χ e V j‖^2)+
      (2*Real.pi)⁻¹*(∫t:ℝ,ActualFrickeDensity.actualDensity χ t*weight (LogSchwartzSeed.seed F) t*
        ‖heckePolynomial χ s a n t‖^2)+‖OriginalFrickeChannelParseval.residual χ hχ V‖^2 := by
  rw [← OriginalNoncompactFiniteVector.norm_sq_eq F hF hFm hCF hFb he χ s
    (fun i => a i*conj (χ (n i:ZMod q))) n hn,OriginalFrickeChannelParseval.norm_sq_identity χ hχ e]
  rw [integral_congr_ae (density_norm_ae F hF hFm hCF hFb he χ hχ s a n hn N hN hnN hi)]

include hFm hCF hFb he hi hN hnN hF hχ hn in
/-- Genuine cusp and selected continuous spectrum are bounded by the exact full-modulus geometry. -/
theorem joint_bessel {ι : Type*} (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) :
    (∑'j,‖OriginalPoincareParseval.coefficient χ e V j‖^2)+
      (2*Real.pi)⁻¹*(∫t:ℝ,ActualFrickeDensity.actualDensity χ t*weight (LogSchwartzSeed.seed F) t*
        ‖heckePolynomial χ s a n t‖^2) ≤
      OriginalNoncompactFiniteVector.geometry χ s (fun i => a i*conj (χ (n i:ZMod q))) n (LogSchwartzSeed.seed F) := by
  rw [norm_sq_identity F hF hFm hCF hFb he χ hχ s a n hn N hN hnN hi e]
  exact le_add_of_nonneg_right (sq_nonneg _)

end DirichletWeylBound.OriginalNoncompactSpectralIdentity
