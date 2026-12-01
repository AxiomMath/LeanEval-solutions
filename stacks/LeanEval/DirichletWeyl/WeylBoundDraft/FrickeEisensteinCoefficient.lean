module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCriticalDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinNonzeroQuotient
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCoefficientUniform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeEisensteinCoefficient
open Complex FrickeRamanujanSeries EisensteinCriticalDomain
variable {q : ℕ} [NeZero q]

omit [NeZero q] in
lemma polynomial_differentiable (θ : DirichletCharacter ℂ q) (n : ℤ) (z : ℂ) :
    DifferentiableAt ℂ (divisorPolynomial θ n) z := by
  unfold divisorPolynomial
  apply DifferentiableAt.fun_sum
  intro ell hell
  have he : (ell:ℂ)≠0 := by exact_mod_cast (Nat.pos_of_mem_divisors hell).ne'
  exact (((differentiableAt_const (1:ℂ)).sub differentiableAt_id).const_cpow (.inl he)).const_mul _

/-- The actual scalar normalization at cusp zero, before its finite divisor polynomial. -/
def prefactor (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (q:ℂ)^(-s)*(2*(Real.pi:ℂ)^s/Gamma s)/((χ⁻¹)^2).LFunction (2*s)

/-- Exact explicit continuation of a signed nonzero cusp-zero coefficient. -/
def extension (χ : DirichletCharacter ℂ q) (n : ℤ) (y : ℝ) (s : ℂ) : ℂ :=
  prefactor χ s*divisorPolynomial ((χ⁻¹)^2) n (2*s)*((|(n:ℝ)|:ℝ):ℂ)^(s-1/2)*
    (Real.sqrt y:ℂ)*BesselK.K (s-1/2) (2*Real.pi*|(n:ℝ)| * y)

lemma prefactor_differentiable (χ : DirichletCharacter ℂ q) (s : ℂ)
    (hreg : 2*s≠1 ∨ (χ⁻¹)^2≠1) (hne : ((χ⁻¹)^2).LFunction (2*s)≠0) :
    DifferentiableAt ℂ (prefactor χ) s := by
  have hq : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpi : (Real.pi:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp : DifferentiableAt ℂ (fun u : ℂ => (q:ℂ)^(-u)) s :=
    differentiableAt_id.neg.const_cpow (.inl hq)
  have hpre : DifferentiableAt ℂ (fun u : ℂ => 2*(Real.pi:ℂ)^u/Gamma u) s := by
    simpa only [div_eq_mul_inv] using!
      ((differentiableAt_id.const_cpow (.inl hpi)).const_mul 2).mul (differentiable_one_div_Gamma s)
  have hL := (DirichletCharacter.differentiableAt_LFunction ((χ⁻¹)^2) (2*s) hreg).comp s
    ((differentiableAt_const (2:ℂ)).mul differentiableAt_id)
  exact (hp.mul hpre).div hL hne

lemma extension_differentiable (χ : DirichletCharacter ℂ q) {n : ℤ} (hn : n≠0)
    {y : ℝ} (hy : 0<y) (s : ℂ)
    (hreg : 2*s≠1 ∨ (χ⁻¹)^2≠1) (hne : ((χ⁻¹)^2).LFunction (2*s)≠0) :
    DifferentiableAt ℂ (extension χ n y) s := by
  have htwo : DifferentiableAt ℂ (fun u : ℂ => 2*u) s :=
    (differentiableAt_const (2:ℂ)).mul differentiableAt_id
  have hpoly := (polynomial_differentiable ((χ⁻¹)^2) n (2*s)).comp s htwo
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
  have hnC : ((|(n:ℝ)|:ℝ):ℂ)≠0 := ofReal_ne_zero.mpr (abs_ne_zero.mpr hnR)
  have harg : 0<2*Real.pi*|(n:ℝ)| * y := by positivity
  have hshift : DifferentiableAt ℂ (fun u : ℂ => u-1/2) s := differentiableAt_id.sub_const _
  have hK := (BesselK.differentiable_K_order harg (s-1/2)).comp s hshift
  exact ((((prefactor_differentiable χ s hreg hne).mul hpoly).mul
    (hshift.const_cpow (.inl hnC))).mul_const _).mul
    hK

lemma analytic_spectral (χ : DirichletCharacter ℂ q) {n : ℤ} (hn : n≠0)
    {y : ℝ} (hy : 0<y) :
    AnalyticOnNhd ℂ (extension χ n y) EisensteinCoefficientUniform.spectralDomain := by
  apply DifferentiableOn.analyticOnNhd _ EisensteinCoefficientUniform.isOpen_spectralDomain
  intro s hs
  have hreg : 2*s≠1 := by intro h; have := congrArg Complex.re h; simp at this; change 1/2<s.re at hs; linarith
  exact (extension_differentiable χ hn hy s (.inl hreg)
    (EisensteinTwistedMoebius.LFunction_ne_zero _ (by change 1/2<s.re at hs; simp; linarith))).differentiableWithinAt

lemma analytic_good (χ : DirichletCharacter ℂ q) {n : ℤ} (hn : n≠0)
    {y : ℝ} (hy : 0<y) : AnalyticOnNhd ℂ (extension χ n y) (goodDomain (χ⁻¹)) := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_goodDomain (χ⁻¹))
  intro s hs
  exact (extension_differentiable χ hn hy s (L_regular (χ⁻¹) hs) hs.2.2.2).differentiableWithinAt

/-- The coefficient of index one has a genuinely nonzero scalar at every nonquadratic critical point. -/
lemma prefactor_critical_ne_zero (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hχ : (χ⁻¹)^2≠1) : prefactor χ (criticalPoint t)≠0 := by
  unfold prefactor
  apply div_ne_zero
  · apply mul_ne_zero
    · exact cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
    · apply div_ne_zero
      · exact mul_ne_zero (by norm_num) (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)))
      · exact Gamma_ne_zero_of_re_pos (by simp)
  · exact critical_denominator_ne_zero (χ⁻¹) t (.inr hχ)

/-- Agreement with the actual convergent coefficient was proved by row sums and Bessel integration. -/
lemma convergent (χ : DirichletCharacter ℂ q) (hq : q≠1) {s : ℂ} (hs : 1<s.re)
    {n : ℤ} (hn : n≠0) (y : ℝ) (hy : 0<y) :
    FrickeEisensteinIntegration.coefficient χ s n y hy=extension χ n y s := by
  rw [FrickeEisensteinFourier.coefficient_nonzero χ hq hs hn y hy]
  unfold extension prefactor FrickeEisensteinFourier.arithmeticFactor
  ring

end DirichletWeylBound.FrickeEisensteinCoefficient
