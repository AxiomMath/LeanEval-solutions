module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticPoincareConstant
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticFrickeFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareUpperSupport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticLevelOneFricke
open Complex MeasureTheory Set Filter CompactQuotientL2 PoincareUnfolding CongruenceSubgroup
open EisensteinCriticalDomain EisensteinRegularizedContinuation EisensteinCoefficientUniform
open scoped ComplexConjugate Topology

/-- At level one the actual Fricke matrix is the modular S action. -/
lemma action (z : UpperHalfPlane) : FrickeMatrix.W 1 • z = ModularGroup.S • z := by
  apply UpperHalfPlane.ext
  rw [FrickeMatrix.coe_smul, UpperHalfPlane.modular_S_smul]
  simp [div_eq_mul_inv]

/-- The same matrix belongs to the full level-one congruence group. -/
def element : Gamma0 1 := ⟨ModularGroup.S, by rw [Gamma0_mem]; exact Subsingleton.elim _ _⟩

lemma quadratic (χ : DirichletCharacter ℂ 1) : χ ^ 2 = 1 := Subsingleton.elim _ _

lemma pull_representative (χ : DirichletCharacter ℂ 1) (F : DomainL2 1) (z : UpperHalfPlane) :
    CuspidalZeroMode.representative χ F (FrickeMatrix.W 1 • z) = CuspidalZeroMode.representative χ F z := by
  rw [action]
  have h := CuspidalZeroMode.representative_automorphic χ F (HyperbolicQuotient.gamma0Projection 1 element) z
  rw [HyperbolicQuotient.gamma0Projection_smul, EffectiveNebentypus.character_projection,
    QuadraticConstantVector.nebentypus_one χ (quadratic χ), one_mul] at h
  exact h

lemma operator (χ : DirichletCharacter ℂ 1) (F : DomainL2 1) : OriginalFricke.operator χ F = F := by
  apply Lp.ext
  filter_upwards [OriginalFricke.value_ae χ F, CuspidalZeroMode.representative_ae_domain χ F] with z hv hf
  exact hv.trans ((pull_representative χ F z).trans hf)

lemma pull_eisenstein (χ : DirichletCharacter ℂ 1) (s : ℂ) (z : UpperHalfPlane) :
    NonholomorphicEisenstein.eisenstein χ s (FrickeMatrix.W 1 • z) =
      NonholomorphicEisenstein.eisenstein χ s z := by
  rw [action]
  have h := NonholomorphicEisenstein.eisenstein_smul χ s element z
  rw [QuadraticConstantVector.nebentypus_one χ (quadratic χ), one_mul] at h
  exact h

lemma polynomial (χ : DirichletCharacter ℂ 1) (n : ℤ) (s : ℂ) :
    EisensteinNonzeroLSeries.divisorPolynomial (χ ^ 2) n s =
      FrickeRamanujanSeries.divisorPolynomial ((χ⁻¹) ^ 2) n s := by
  rw [quadratic, quadratic (χ⁻¹)]
  simp only [EisensteinNonzeroLSeries.divisorPolynomial, FrickeRamanujanSeries.divisorPolynomial,
    FrickeRamanujan.gauss_one, FrickeRamanujan.one_modOne, mul_one, one_mul]

lemma extension (χ : DirichletCharacter ℂ 1) (n : ℤ) (y : ℝ) (s : ℂ) :
    EisensteinNonzeroQuotient.coefficientExtension χ n y s =
      FrickeEisensteinCoefficient.extension χ n y s := by
  unfold EisensteinNonzeroQuotient.coefficientExtension EisensteinNonzeroQuotient.arithmeticFactor
    FrickeEisensteinCoefficient.extension FrickeEisensteinCoefficient.prefactor
  rw [polynomial]
  simp only [Nat.cast_one, Complex.one_cpow, one_mul, quadratic χ, quadratic (χ⁻¹)]
  ring

lemma convergent (χ : DirichletCharacter ℂ 1) {n : ℤ} (hn : n ≠ 0) (y : ℝ) (hy : 0 < y)
    {s : ℂ} (hs : 1 < s.re) :
    FrickeEisensteinContinuation.coefficient χ n y hy s = FrickeEisensteinCoefficient.extension χ n y s := by
  have hi : χ⁻¹ = χ := Subsingleton.elim _ _
  calc
    _ = EisensteinNonzeroFourier.fourierCoefficient χ s n y hy := by
      unfold FrickeEisensteinContinuation.coefficient FrickeEisensteinContinuation.value
        EisensteinNonzeroFourier.fourierCoefficient
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [continuedE_eq_eisenstein_upper (χ⁻¹) hs, hi, pull_eisenstein]
    _ = _ := (EisensteinNonzeroQuotient.fourierCoefficient_quotient χ hs hn y hy).trans
      (extension χ n y s)

/-- The original scalar continuation is also correct at level one. -/
lemma coefficient_spectral (χ : DirichletCharacter ℂ 1) {n : ℤ} (hn : n ≠ 0) (y : ℝ) (hy : 0 < y)
    {s : ℂ} (hs : 1/2 < s.re) (hs1 : s ≠ 1) :
    FrickeEisensteinContinuation.coefficient χ n y hy s = FrickeEisensteinCoefficient.extension χ n y s := by
  have htwo : (2:ℂ) ∈ spectralDomain := by norm_num [spectralDomain]
  have he : QuadraticFrickeFourier.regularizedCoefficient χ n y hy s =
      (s - 1) * FrickeEisensteinCoefficient.extension χ n y s := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (QuadraticFrickeFourier.analytic_regularized χ n y hy)
      ((analyticOnNhd_id.sub analyticOnNhd_const).mul (FrickeEisensteinCoefficient.analytic_spectral χ hn hy))
      isPreconnected_spectralDomain htwo ?_ hs
    refine Filter.eventually_of_mem (U := {u : ℂ | 1 < u.re}) ?_ (fun u hu => ?_)
    · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 1 < (2:ℂ).re)
    · change QuadraticFrickeFourier.regularizedCoefficient χ n y hy u = (u - 1) * _
      rw [QuadraticFrickeFourier.regularizedCoefficient_eq χ n y hy (by intro h; simp [h] at hu),
        convergent χ hn y hy hu]
  rw [QuadraticFrickeFourier.regularizedCoefficient_eq χ n y hy hs1] at he
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs1) he

/-- Both the modular level-one branch and the genuine distinct-cusp branch have the same explicit scalar. -/
lemma coefficient_spectral_all {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {n : ℤ} (hn : n ≠ 0) (y : ℝ) (hy : 0 < y) {s : ℂ} (hs : 1/2 < s.re) (hs1 : s ≠ 1) :
    FrickeEisensteinContinuation.coefficient χ n y hy s = FrickeEisensteinCoefficient.extension χ n y s := by
  by_cases hq : q = 1
  · subst q
    exact coefficient_spectral χ hn y hy hs hs1
  · exact QuadraticFrickeFourier.eq_spectral χ hq hn y hy hs hs1

theorem coefficient_critical_all {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {n : ℤ} (hn : n≠0) (y : ℝ) (hy : 0<y) (t : ℝ) (ht : t≠0) :
    FrickeEisensteinContinuation.coefficient χ n y hy (criticalPoint t)=
      FrickeEisensteinCoefficient.extension χ n y (criticalPoint t) := by
  have hm := criticalPoint_mem (χ⁻¹) t (.inl ht)
  have hf := ((QuadraticFrickeFourier.analytic_good χ n y hy) _ hm).continuousAt
  have hg := ((FrickeEisensteinCoefficient.analytic_good χ hn hy) _ hm).continuousAt
  have hp : Tendsto (fun σ : ℝ => criticalPoint t+(σ:ℂ)) (𝓝 (0:ℝ)) (𝓝 (criticalPoint t)) := by
    simpa using (show ContinuousAt (fun σ : ℝ => criticalPoint t+(σ:ℂ)) 0 by fun_prop).tendsto
  have hfl := (hf.tendsto.comp hp).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hgl := (hg.tendsto.comp hp).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have he : (fun σ : ℝ => FrickeEisensteinContinuation.coefficient χ n y hy (criticalPoint t+(σ:ℂ))) =ᶠ[𝓝[>] (0:ℝ)]
      fun σ => FrickeEisensteinCoefficient.extension χ n y (criticalPoint t+(σ:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    apply coefficient_spectral_all χ hn y hy
    · simpa using hσ
    · intro h
      have he := congrArg Complex.im h
      simp at he
      exact ht he
  exact tendsto_nhds_unique (hfl.congr' he) hgl

end DirichletWeylBound.QuadraticLevelOneFricke
