module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLLowGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestSeedExponential
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCompactContinuity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLowTestGeometry
open Real Complex MeasureTheory Set Filter OriginalKLLowTest
open scoped Topology

/-- The actual low-test common-seed modulus series is absolutely convergent. -/
theorem summable_norm (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    Summable (fun r:ℕ+ => ‖OriginalGramModulusLimit.term χ n m (seed T) (seed T) r‖) := by
  obtain ⟨C,hC,hb⟩ := LowTestSeedExponential.global_bound T hT
  simpa only [←seed_eq T hT] using OriginalGramModulusLimit.summable_norm
    (profile T hT) (profile T hT) (LowTestSeedExponential.integrable_moment T hT)
    hC hb n m hn hm χ

/-- The genuine low-test cutoff geometry tends to the full original geometry. -/
theorem tendsto_geometry (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (hn : ∀i∈s,0<n i) (N : ℕ) (hN : 0<N) :
    Tendsto (fun k:ℕ => OriginalCompactGeometricLimit.geometry χ s a n N hN (seed T) k)
      atTop (𝓝 (OriginalNoncompactGeometricBound.geometry χ s a n (seed T))) := by
  obtain ⟨C,hC,hb⟩ := LowTestSeedExponential.global_bound T hT
  have he := (isometry T hT).1
  rw [seed_eq T hT] at he
  simpa only [←seed_eq T hT] using OriginalNoncompactGeometricBound.tendsto_geometry
    (profile T hT) (profile T hT).continuous.measurable
    (LowTestSeedExponential.integrable_moment T hT) hC hb he χ s a n hn N hN

/-- Actual low-test spectral geometry, with all analytic seed assumptions discharged. -/
theorem bound (T : ℝ) (hT : 0<T)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (N : ℕ) (hN : 0<N) (hn : ∀i,0<n i) (hnN : ∀i,n i≤N) (hinj : Set.InjOn n (s:Set κ)) :
    (∫⁻t:ℝ,ENNReal.ofReal (ActualFrickeDensity.actualDensity χ t*
      (SpectralTest.lowTest T (t:ℂ)).re*‖OriginalFrickeCommonBessel.heckePolynomial χ s a n t‖^2)) ≤
      ENNReal.ofReal (2*Real.pi*OriginalNoncompactGeometricBound.geometry χ s a n (seed T)) := by
  obtain ⟨C,hC,hb⟩ := LowTestSeedExponential.global_bound T hT
  exact OriginalKLLowGeometry.geometric_bound T hT (LowTestSeedExponential.integrable_moment T hT)
    hC hb χ hχ s a n N hN hn hnN hinj

variable (T : ℝ) (hT : 0<T)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (N : ℕ) (hN : 0<N) (hn : ∀i,0<n i) (hnN : ∀i,n i≤N) (hinj : Set.InjOn n (s:Set κ))

/-- The literal selected low-test spectral integrand. -/
def density (t : ℝ) : ℝ := ActualFrickeDensity.actualDensity χ t*
    (SpectralTest.lowTest T (t:ℂ)).re*‖OriginalFrickeCommonBessel.heckePolynomial χ s a n t‖^2

lemma density_nonneg (t : ℝ) : 0≤density T χ s a n t :=
  mul_nonneg (mul_nonneg (ActualFrickeDensity.nonneg χ t)
    (SpectralTest.lowTest_real_nonneg T t)) (sq_nonneg _)

lemma measurable_density : Measurable (density T χ s a n) := by
  have hp : Continuous (OriginalFrickeCommonBessel.heckePolynomial χ s a n) := by
    unfold OriginalFrickeCommonBessel.heckePolynomial
    apply continuous_finsetSum
    intro i hi
    exact continuous_const.mul (Complex.continuous_conj.comp
      ((EisensteinCompactContinuity.continuous_coefficient χ (n i)).comp continuous_neg))
  have ht : Continuous (fun t:ℝ => (SpectralTest.lowTest T (t:ℂ)).re) :=
    Complex.continuous_re.comp ((SpectralTest.differentiable_lowTest T).continuous.comp Complex.continuous_ofReal)
  exact ((ActualFrickeDensity.measurable χ).mul ht.measurable).mul (hp.norm.pow 2).measurable

include hT hχ hN hn hnN hinj in
/-- Absolute convergence of the full actual low-test continuous spectral integral. -/
theorem integrable_density : Integrable (density T χ s a n) := by
  refine ⟨(measurable_density T χ s a n).aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (density_nonneg T χ s a n))).mpr
  exact (bound T hT χ hχ s a n N hN hn hnN hinj).trans_lt ENNReal.ofReal_lt_top

include hT hχ hN hn hnN hinj in
/-- The full noncompact geometric expression is nonnegative as a limit of actual bounds. -/
theorem geometry_nonneg : 0≤OriginalNoncompactGeometricBound.geometry χ s a n (seed T) := by
  apply ge_of_tendsto (tendsto_geometry T hT χ s a n (fun i _ => hn i) N hN)
  apply Filter.Eventually.of_forall
  intro k
  have hf : ContinuousOn (seed T) (Ioi 0) := by
    rw [seed_eq T hT]
    exact LogSchwartzSeed.continuousOn (profile T hT).continuous
  have hb := OriginalCommonSpectralDiagonal.bound χ hχ s a n N hN hn hnN hinj
    (PositiveSeedApproximation.approximation k (seed T)) (PositiveSeedApproximation.continuous k hf)
    (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (PositiveHeightCutoff.radius_pos k).le
    (PositiveSeedApproximation.support k (seed T))
  apply le_trans _ hb
  apply mul_nonneg (inv_nonneg.mpr (by positivity))
  apply integral_nonneg
  intro t
  exact mul_nonneg (mul_nonneg (ActualFrickeDensity.nonneg χ t)
    (OriginalFrickeCommonBessel.weight_nonneg _ _)) (sq_nonneg _)

include hT hχ hN hn hnN hinj in
/-- The genuine ordinary integral obeys the exact full diagonal-plus-modulus bound. -/
theorem integral_bound : (∫t:ℝ,density T χ s a n t)≤
    2*Real.pi*OriginalNoncompactGeometricBound.geometry χ s a n (seed T) := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (density_nonneg T χ s a n))
    (measurable_density T χ s a n).aestronglyMeasurable]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (bound T hT χ hχ s a n N hN hn hnN hinj)
  exact h.trans_eq (ENNReal.toReal_ofReal (mul_nonneg (by positivity)
    (geometry_nonneg T hT χ hχ s a n N hN hn hnN hinj)))

end DirichletWeylBound.OriginalLowTestGeometry
