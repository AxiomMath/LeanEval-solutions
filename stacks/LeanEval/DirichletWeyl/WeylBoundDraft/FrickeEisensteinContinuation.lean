module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactContinuedEisenstein

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeEisensteinContinuation
open Complex MeasureTheory Set Filter PoincareFourier
open EisensteinContinuation EisensteinCoefficientUniform EisensteinCriticalDomain
open scoped Topology
variable {q : ℕ} [NeZero q]

omit [NeZero q] in
lemma inverse_nonquadratic (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1) : (χ⁻¹)^2≠1 := by
  intro h
  apply hχ
  have hh := congrArg (fun ψ : DirichletCharacter ℂ q => ψ⁻¹) h
  simpa using hh

/-- The actual continued Eisenstein function transported by the genuine Fricke action. -/
def value (χ : DirichletCharacter ℂ q) (s : ℂ) (z : UpperHalfPlane) : ℂ :=
  continuedE (χ⁻¹) s ((FrickeMatrix.W q • z).re,(FrickeMatrix.W q • z).im)

def coefficient (χ : DirichletCharacter ℂ q) (n : ℤ) (y : ℝ) (hy : 0<y) (s : ℂ) : ℂ :=
  ∫ x : ℝ in 0..1, value χ s (point x y hy)*phase (-(n:ℝ)*x)

lemma analytic_spectral (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    (n : ℤ) (y : ℝ) (hy : 0<y) :
    AnalyticOnNhd ℂ (coefficient χ n y hy) spectralDomain :=
  CompactContinuedEisenstein.analytic_curve_integral (χ⁻¹) (inverse_nonquadratic χ hχ)
    (fun x => FrickeMatrix.W q • point x y hy)
    ((continuous_const_smul (FrickeMatrix.W q)).comp (continuous_point y hy)) n
    isOpen_spectralDomain (continuousOn_prefactor (χ⁻¹))
    (fun _ hp => ContinuedEisensteinCompact.analytic_spectral (χ⁻¹) (inverse_nonquadratic χ hχ) hp)

lemma analytic_good (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    (n : ℤ) (y : ℝ) (hy : 0<y) :
    AnalyticOnNhd ℂ (coefficient χ n y hy) (goodDomain (χ⁻¹)) :=
  CompactContinuedEisenstein.analytic_curve_integral (χ⁻¹) (inverse_nonquadratic χ hχ)
    (fun x => FrickeMatrix.W q • point x y hy)
    ((continuous_const_smul (FrickeMatrix.W q)).comp (continuous_point y hy)) n
    (isOpen_goodDomain (χ⁻¹)) (EisensteinCriticalLine.continuousOn_prefactor_good (χ⁻¹))
    (fun _ hp => EisensteinCriticalLine.analyticOnNhd_continuedE_good (χ⁻¹) hp)

lemma convergent (χ : DirichletCharacter ℂ q) (n : ℤ) (y : ℝ) (hy : 0<y)
    {s : ℂ} (hs : 1<s.re) :
    coefficient χ n y hy s=FrickeEisensteinIntegration.coefficient χ s n y hy := by
  unfold coefficient FrickeEisensteinIntegration.coefficient value FrickeEisensteinIntegration.value
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [EisensteinRegularizedContinuation.continuedE_eq_eisenstein_upper (χ⁻¹) hs]

/-- Equality of the actual and explicit coefficient on the whole spectral half-plane. -/
theorem eq_spectral (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    {n : ℤ} (hn : n≠0) (y : ℝ) (hy : 0<y) {s : ℂ} (hs : 1/2<s.re) :
    coefficient χ n y hy s=FrickeEisensteinCoefficient.extension χ n y s := by
  have htwo : (2:ℂ)∈spectralDomain := by norm_num [spectralDomain]
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (analytic_spectral χ hχ n y hy) (FrickeEisensteinCoefficient.analytic_spectral χ hn hy)
    EisensteinRegularizedContinuation.isPreconnected_spectralDomain htwo ?_ hs
  refine Filter.eventually_of_mem (U:={u : ℂ | 1<u.re}) ?_ (fun u hu => ?_)
  · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 1<(2:ℂ).re)
  · exact (convergent χ n y hy hu).trans (FrickeEisensteinCoefficient.convergent χ
      (FrickeEisensteinRows.level_ne_one χ hχ) hu hn y hy)

/-- The signed Fourier coefficient of the actual continued E0 at every critical point. -/
theorem eq_critical (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    {n : ℤ} (hn : n≠0) (y : ℝ) (hy : 0<y) (t : ℝ) :
    coefficient χ n y hy (criticalPoint t)=
      FrickeEisensteinCoefficient.extension χ n y (criticalPoint t) := by
  have hm := criticalPoint_mem (χ⁻¹) t (.inr (inverse_nonquadratic χ hχ))
  have hf := ((analytic_good χ hχ n y hy) _ hm).continuousAt
  have hg := ((FrickeEisensteinCoefficient.analytic_good χ hn hy) _ hm).continuousAt
  have hp : Tendsto (fun σ : ℝ => criticalPoint t+(σ:ℂ)) (𝓝 (0:ℝ)) (𝓝 (criticalPoint t)) := by
    simpa using (show ContinuousAt (fun σ : ℝ => criticalPoint t+(σ:ℂ)) 0 by fun_prop).tendsto
  have hfl := (hf.tendsto.comp hp).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hgl := (hg.tendsto.comp hp).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have he : (fun σ : ℝ => coefficient χ n y hy (criticalPoint t+(σ:ℂ))) =ᶠ[𝓝[>] (0:ℝ)]
      fun σ => FrickeEisensteinCoefficient.extension χ n y (criticalPoint t+(σ:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    apply eq_spectral χ hχ hn y hy
    simpa using hσ
  have hh := tendsto_nhds_unique (hfl.congr' he) hgl
  simpa using hh

end DirichletWeylBound.FrickeEisensteinContinuation
