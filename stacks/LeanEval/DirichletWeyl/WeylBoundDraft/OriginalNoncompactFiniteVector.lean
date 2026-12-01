module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNoncompactPoincare
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeFiniteBessel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalNoncompactFiniteVector
open Real MeasureTheory Set Filter UniversalKernelCubicBound
open CompactQuotientL2 OriginalNoncompactPoincare
open scoped Topology ComplexConjugate

/-- The literal finite linear combination of the true original noncompact Poincare limits. -/
def value {q : ℕ} (χ : DirichletCharacter ℂ q) {κ : Type*}
    (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (hn : ∀i,0<n i)
    (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) : DomainL2 q :=
  ∑i∈s,a i • vector χ (n i) (hn i) φ hφ

/-- Exact finite geometry, with all cross indices and character factors supplied by the amplitudes. -/
def geometry {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {κ : Type*}
    (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (φ : ℝ→ℂ) : ℝ :=
  (∑j∈s,∑i∈s,conj (a j)*a i*OriginalMixedGramLimit.gramLimit χ (n i) (n j) φ).re

variable (F : ℝ→ℂ) (hF : Continuous F)
  (hFm : Integrable (momentDensity F)) {CF : ℝ} (hCF : 0≤CF)
  (hFb : ∀r,‖F r‖≤CF*exp r)
  (he : IntegrableOn (fun y:ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
  {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
  {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (hn : ∀i,0<n i)

include hFm hCF hFb he

/-- Strong convergence of every finite original vector, without spectral completeness assumptions. -/
theorem tendsto_value :
    Tendsto (fun k:ℕ => ∑i∈s,a i • compactVector χ (n i) (hn i)
      (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF) k) atTop
      (𝓝 (value χ s a n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF))) := by
  apply tendsto_finsetSum s
  intro i hi
  exact (tendsto_vector F hF hFm hCF hFb he χ (n i) (hn i)).const_smul (a i)

/-- The finite limit has exactly the full original diagonal-plus-modulus squared norm. -/
theorem norm_sq_eq :
    ‖value χ s a n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)‖^2 =
      geometry χ s a n (LogSchwartzSeed.seed F) := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  apply congrArg Complex.re
  unfold value
  rw [sum_inner]
  simp only [inner_smul_left,inner_sum,inner_smul_right]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_eq F hF hFm hCF hFb he χ]
  ring

/-- Actual compact finite vectors from the pre-existing original API converge to the finite limit. -/
theorem tendsto_original (N : ℕ) (hN : 0<N) (hnN : ∀i,n i≤N) :
    Tendsto (fun k:ℕ => OriginalEisensteinFiniteGram.vector χ s a (fun i => (n i:ℤ))
      (fun i => PoincareBesselScaling.seed (n i) (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F)))
      (fun i => PoincareBesselScaling.continuous (n i) _
        (PositiveSeedApproximation.continuous k (LogSchwartzSeed.continuousOn hF)))
      (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (by exact_mod_cast hN))
      (fun i => PoincareBesselScaling.support_uniform (n i) N (hn i) (hnN i) _
        (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (PositiveHeightCutoff.radius_pos k).le
        (PositiveSeedApproximation.support k _))) atTop
      (𝓝 (value χ s a n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF))) := by
  exact tendsto_value F hF hFm hCF hFb he χ s a n hn

/-- The genuine character-twisted compact Fricke vectors converge to the same twisted limit. -/
theorem tendsto_twisted (N : ℕ) (hN : 0<N) (hnN : ∀i,n i≤N) :
    Tendsto (fun k:ℕ => OriginalFrickeFiniteBessel.twistedVector χ s a n
      (fun i => PoincareBesselScaling.seed (n i) (PositiveSeedApproximation.approximation k (LogSchwartzSeed.seed F)))
      (fun i => PoincareBesselScaling.continuous (n i) _
        (PositiveSeedApproximation.continuous k (LogSchwartzSeed.continuousOn hF)))
      (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (by exact_mod_cast hN))
      (fun i => PoincareBesselScaling.support_uniform (n i) N (hn i) (hnN i) _
        (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (PositiveHeightCutoff.radius_pos k).le
        (PositiveSeedApproximation.support k _))) atTop
      (𝓝 (value χ s (fun i => a i*conj (χ (n i:ZMod q))) n hn
        (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF))) :=
  tendsto_original F hF hFm hCF hFb he χ s (fun i => a i*conj (χ (n i:ZMod q))) n hn N hN hnN

/-- Every original cusp coefficient converges as an actual Hilbert-space inner product. -/
theorem tendsto_cusp {ι : Type*} (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (j : ι) :
    Tendsto (fun k:ℕ => ∑i∈s,a i*OriginalPoincareParseval.coefficient χ e
      (compactVector χ (n i) (hn i) (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF) k) j) atTop
      (𝓝 (OriginalPoincareParseval.coefficient χ e
        (value χ s a n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)) j)) := by
  have ht := (tendsto_const_nhds (x := (e j).val)).inner (𝕜:=ℂ) (tendsto_value F hF hFm hCF hFb he χ s a n hn)
  simpa only [OriginalPoincareParseval.coefficient,inner_sum,inner_smul_right] using ht

/-- The true selected Fricke channel projection converges strongly with the finite original vector. -/
theorem tendsto_projection (hχ : χ^2≠1) :
    Tendsto (fun k:ℕ => OriginalFrickeChannel.projection χ hχ
      (∑i∈s,a i • compactVector χ (n i) (hn i) (LogSchwartzSeed.seed F)
        (LogSchwartzSeed.continuousOn hF) k)) atTop
      (𝓝 (OriginalFrickeChannel.projection χ hχ
        (value χ s a n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)))) :=
  (OriginalFrickeChannel.projection χ hχ).continuous.continuousAt.tendsto.comp
    (tendsto_value F hF hFm hCF hFb he χ s a n hn)

end DirichletWeylBound.OriginalNoncompactFiniteVector
