module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCompactCurve
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinIndexOne

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticFrickeFourier
open Complex MeasureTheory Set Filter PoincareFourier
open EisensteinContinuation EisensteinCoefficientUniform EisensteinCriticalDomain
open EisensteinRegularizedContinuation FrickeEisensteinContinuation
open scoped Topology
variable {q : ℕ} [NeZero q]

/-- The literal Fourier coefficient of the pole-removed cusp-zero Eisenstein function. -/
def regularizedCoefficient (χ : DirichletCharacter ℂ q) (n : ℤ) (y : ℝ) (hy : 0<y) (s : ℂ) : ℂ :=
  ∫ x : ℝ in 0..1, regularizedE (χ⁻¹) s
    ((FrickeMatrix.W q • point x y hy).re,(FrickeMatrix.W q • point x y hy).im)*phase (-(n:ℝ)*x)

lemma regularizedCoefficient_eq (χ : DirichletCharacter ℂ q) (n : ℤ) (y : ℝ) (hy : 0<y)
    {s : ℂ} (hs : s≠1) : regularizedCoefficient χ n y hy s=(s-1)*coefficient χ n y hy s := by
  unfold regularizedCoefficient FrickeEisensteinContinuation.coefficient FrickeEisensteinContinuation.value
  simp only [regularizedE_eq _ hs, mul_assoc]
  exact intervalIntegral.integral_const_mul _ _

lemma analytic_regularized (χ : DirichletCharacter ℂ q) (n : ℤ) (y : ℝ) (hy : 0<y) :
    AnalyticOnNhd ℂ (regularizedCoefficient χ n y hy) spectralDomain :=
  EisensteinCompactCurve.regularized (χ⁻¹) (fun x => FrickeMatrix.W q • point x y hy)
    ((continuous_const_smul (FrickeMatrix.W q)).comp (continuous_point y hy)) n

lemma analytic_good (χ : DirichletCharacter ℂ q) (n : ℤ) (y : ℝ) (hy : 0<y) :
    AnalyticOnNhd ℂ (coefficient χ n y hy) (goodDomain (χ⁻¹)) :=
  EisensteinCompactCurve.good (χ⁻¹) (fun x => FrickeMatrix.W q • point x y hy)
    ((continuous_const_smul (FrickeMatrix.W q)).comp (continuous_point y hy)) n

/-- Holomorphic uniqueness is applied on the connected unpunctured half-plane. -/
theorem regularized_eq_spectral (χ : DirichletCharacter ℂ q) (hq : q≠1)
    {n : ℤ} (hn : n≠0) (y : ℝ) (hy : 0<y) {s : ℂ} (hs : 1/2<s.re) :
    regularizedCoefficient χ n y hy s=(s-1)*FrickeEisensteinCoefficient.extension χ n y s := by
  have htwo : (2:ℂ)∈spectralDomain := by norm_num [spectralDomain]
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (analytic_regularized χ n y hy)
    ((analyticOnNhd_id.sub analyticOnNhd_const).mul (FrickeEisensteinCoefficient.analytic_spectral χ hn hy))
    isPreconnected_spectralDomain htwo ?_ hs
  refine Filter.eventually_of_mem (U:={u : ℂ | 1<u.re}) ?_ (fun u hu => ?_)
  · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 1<(2:ℂ).re)
  · have hu1 : u≠1 := by intro h; simp [h] at hu
    rw [regularizedCoefficient_eq χ n y hy hu1,FrickeEisensteinContinuation.convergent χ n y hy hu,
      FrickeEisensteinCoefficient.convergent χ hq hu hn y hy]
    rfl

/-- Arbitrary characters, including quadratic ones, away from the actual Eisenstein pole. -/
theorem eq_spectral (χ : DirichletCharacter ℂ q) (hq : q≠1)
    {n : ℤ} (hn : n≠0) (y : ℝ) (hy : 0<y) {s : ℂ} (hs : 1/2<s.re) (hs1 : s≠1) :
    coefficient χ n y hy s=FrickeEisensteinCoefficient.extension χ n y s := by
  have h := regularized_eq_spectral χ hq hn y hy hs
  rw [regularizedCoefficient_eq χ n y hy hs1] at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs1) h

/-- Every signed nonzero Fourier coefficient at every nonzero critical parameter. -/
theorem eq_critical (χ : DirichletCharacter ℂ q) (hq : q≠1)
    {n : ℤ} (hn : n≠0) (y : ℝ) (hy : 0<y) (t : ℝ) (ht : t≠0) :
    coefficient χ n y hy (criticalPoint t)=
      FrickeEisensteinCoefficient.extension χ n y (criticalPoint t) := by
  have hm := criticalPoint_mem (χ⁻¹) t (.inl ht)
  have hf := ((analytic_good χ n y hy) _ hm).continuousAt
  have hg := ((FrickeEisensteinCoefficient.analytic_good χ hn hy) _ hm).continuousAt
  have hp : Tendsto (fun σ : ℝ => criticalPoint t+(σ:ℂ)) (𝓝 (0:ℝ)) (𝓝 (criticalPoint t)) := by
    simpa using (show ContinuousAt (fun σ : ℝ => criticalPoint t+(σ:ℂ)) 0 by fun_prop).tendsto
  have hfl := (hf.tendsto.comp hp).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hgl := (hg.tendsto.comp hp).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have he : (fun σ : ℝ => coefficient χ n y hy (criticalPoint t+(σ:ℂ))) =ᶠ[𝓝[>] (0:ℝ)]
      fun σ => FrickeEisensteinCoefficient.extension χ n y (criticalPoint t+(σ:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    apply eq_spectral χ hq hn y hy
    · simpa using hσ
    · intro h
      have he := congrArg Complex.im h
      simp at he
      exact ht he
  exact tendsto_nhds_unique (hfl.congr' he) hgl

/-- The original scalar is nonzero without any character-square or parity restriction. -/
lemma prefactor_ne_zero (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : t≠0) :
    FrickeEisensteinCoefficient.prefactor χ (criticalPoint t)≠0 := by
  unfold FrickeEisensteinCoefficient.prefactor
  apply div_ne_zero
  · apply mul_ne_zero
    · exact cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
    · apply div_ne_zero
      · exact mul_ne_zero (by norm_num) (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)))
      · exact Gamma_ne_zero_of_re_pos (by simp)
  · exact critical_denominator_ne_zero (χ⁻¹) t (.inl ht)

/-- The actual index-one normalization, including quadratic characters and even levels. -/
theorem coefficient_one (χ : DirichletCharacter ℂ q) (hq : q≠1) (y : ℝ) (hy : 0<y)
    (t : ℝ) (ht : t≠0) :
    coefficient χ 1 y hy (criticalPoint t)=
      FrickeEisensteinCoefficient.prefactor χ (criticalPoint t)*(Real.sqrt y:ℂ)*
        BesselK.K (criticalPoint t-1/2) (2*Real.pi*y) ∧
      FrickeEisensteinCoefficient.prefactor χ (criticalPoint t)≠0 := by
  constructor
  · rw [eq_critical χ hq (by norm_num) y hy t ht,FrickeEisensteinIndexOne.extension_one]
  · exact prefactor_ne_zero χ t ht

end DirichletWeylBound.QuadraticFrickeFourier
