module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalExceptionalCompletion
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExceptionalAFEWeightDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExceptionalGL2CubicAFE
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistAnalytic
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistIdentification
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalMaassHeckeRelation
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspEigenvaluePositive

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalExceptionalCubicAFE
open Complex EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
  (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
  (μ : ℕ → ℝ)
  (hT : ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
    let : Fact p.Prime := ⟨hp⟩
    χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ u.val=(μ p:ℂ) • u.val)
  (hR : OriginalReflection.operator χ u.val=u.val)

include hc in
/-- Absolute convergence of the actual exceptional four-index series, including zero first coefficient. -/
theorem absolute_convergence (hlam : lam<1/4) :
    let A := OriginalHeckeNormalization.coefficient χ u lam he
    let ν := ExceptionalMaassParameter.parameter lam
    Summable (fun p : EisensteinAFE.CubicIndex q =>
      ‖A p.2.1.val*A (p.2.2.1.val*p.2.2.2.val)/
          ((p.1.val.val:ℂ)*(Real.sqrt ((p.2.1.val*p.2.2.1.val*p.2.2.2.val:ℕ):ℝ):ℂ))*
        ExceptionalAFEWeight.weight χ 1 ν (p.2.1.val/q)*
        ExceptionalAFEWeight.weight χ 2 ν (((p.1.val.val^2*p.2.2.1.val*p.2.2.2.val:ℕ):ℝ)/(q:ℝ)^2)‖) := by
  by_cases hρ : OriginalHeckeCoefficients.coefficient χ u lam he 1=0
  · have hA : OriginalHeckeNormalization.coefficient χ u lam he=0 := by
      funext n
      simp only [OriginalHeckeNormalization.coefficient,hρ,div_zero,Pi.zero_apply]
    simp only [hA,Pi.zero_apply,zero_mul,zero_div,norm_zero]
    exact summable_zero
  · have hL := OriginalCuspEigenvaluePositive.positive_of_first_coefficient χ u lam he hc hρ
    have hν := ExceptionalMaassParameter.abs_parameter_lt_half hL hlam.le
    obtain ⟨C,_hC,hA⟩ := OriginalNormalizedCoefficientGrowth.exists_bound χ u lam he
    have hA' : ∀ n : ℕ, 0<n →
        ‖OriginalHeckeNormalization.coefficient χ u lam he n‖≤C*(n:ℝ)^(2:ℝ) := by
      simpa only [Real.rpow_two] using hA
    simpa only [ExceptionalGL2AFE.cubicTerm_eq] using
      ExceptionalGL2AFE.summable_norm_cubicTerm χ (ExceptionalMaassParameter.parameter lam)
        hν (OriginalHeckeNormalization.coefficient χ u lam he) (by norm_num : (0:ℝ)≤2) hA'

include hχ hc hT hR in
/-- Genuine exceptional original-even cubic AFE. Positivity and central Gamma nonvanishing
are derived from the actual nonzero Fourier coefficient, with no spectral gap assumption. -/
theorem cubic_eq_four_series_of_rho1_ne_zero (hlam : lam<1/4)
    (hρ : OriginalHeckeCoefficients.coefficient χ u lam he 1≠0) :
    let A := OriginalHeckeNormalization.coefficient χ u lam he
    let ν := ExceptionalMaassParameter.parameter lam
    OriginalTwistCompletion.LFunction χ u lam he 1 (1/2)^3 =
      4*∑' d : {d : ℕ+ // d.val.Coprime q}, ∑' n1 : ℕ+, ∑' n2 : ℕ+, ∑' n3 : ℕ+,
        A n1.val*A (n2.val*n3.val)/
          ((d.val.val:ℂ)*(Real.sqrt ((n1.val*n2.val*n3.val:ℕ):ℝ):ℂ))*
        ExceptionalAFEWeight.weight χ 1 ν (n1.val/q)*
        ExceptionalAFEWeight.weight χ 2 ν (((d.val.val^2*n2.val*n3.val:ℕ):ℝ)/(q:ℝ)^2) := by
  have hL := OriginalCuspEigenvaluePositive.positive_of_first_coefficient χ u lam he hc hρ
  have hν := ExceptionalMaassParameter.abs_parameter_lt_half hL hlam.le
  obtain ⟨C,_hC,hA⟩ := OriginalNormalizedCoefficientGrowth.exists_bound χ u lam he
  have hA' : ∀ n : ℕ, 0<n →
      ‖OriginalHeckeNormalization.coefficient χ u lam he n‖≤C*(n:ℝ)^(2:ℝ) := by
    simpa only [Real.rpow_two] using hA
  exact ExceptionalGL2AFE.cubic_eq_four_series χ (ExceptionalMaassParameter.parameter lam) hν
    (OriginalTwistCompletion.LFunction χ u lam he 1)
    (OriginalTwistCompletion.completed χ u lam he 1)
    (OriginalHeckeNormalization.coefficient χ u lam he)
    (OriginalMaassHeckeRelation.relation χ u lam he μ hT hρ)
    (by norm_num : (0:ℝ)≤2) hA'
    (fun s hs => OriginalTwistLSeries.LFunction_eq_LSeries χ hχ u lam he hc μ hT
      1 (by simpa using hR) hL.le (by norm_num) hρ hs)
    (fun s hs => OriginalExceptionalCompletion.completed_eq χ u lam he hlam.le hs)
    (OriginalTwistAnalytic.completed_differentiable χ u lam he hc 1 (by norm_num))
    (fun s => by simpa only [one_mul] using
      OriginalTwistAnalytic.functional_equation χ u lam he hc 1 (by norm_num) s)
    (GL2CompletionAdapter.growth_of_strip_bound
      (OriginalTwistAnalytic.strip_bound χ u lam he hc 1 (by norm_num)))

include hχ hc hT hR in
/-- The actual exceptional cubic AFE includes both first-coefficient branches and the exact factor four over d. -/
theorem cubic_eq_four_series (hlam : lam<1/4) :
    let A := OriginalHeckeNormalization.coefficient χ u lam he
    let ν := ExceptionalMaassParameter.parameter lam
    OriginalTwistCompletion.LFunction χ u lam he 1 (1/2)^3 =
      4*∑' d : {d : ℕ+ // d.val.Coprime q}, ∑' n1 : ℕ+, ∑' n2 : ℕ+, ∑' n3 : ℕ+,
        A n1.val*A (n2.val*n3.val)/
          ((d.val.val:ℂ)*(Real.sqrt ((n1.val*n2.val*n3.val:ℕ):ℝ):ℂ))*
        ExceptionalAFEWeight.weight χ 1 ν (n1.val/q)*
        ExceptionalAFEWeight.weight χ 2 ν (((d.val.val^2*n2.val*n3.val:ℕ):ℝ)/(q:ℝ)^2) := by
  by_cases hρ : OriginalHeckeCoefficients.coefficient χ u lam he 1=0
  · have hz := (OriginalTwistIdentification.zero_branch χ hχ u lam he hc μ hT
      1 (by simpa using hR) hρ).2.2 (1/2)
    have hA : OriginalHeckeNormalization.coefficient χ u lam he=0 := by
      funext n
      simp only [OriginalHeckeNormalization.coefficient,hρ,div_zero,Pi.zero_apply]
    simp only [hA,hz,zero_pow (by norm_num : (3:ℕ)≠0),Pi.zero_apply,zero_mul,
      zero_div,tsum_zero,mul_zero]
  · exact cubic_eq_four_series_of_rho1_ne_zero χ hχ u lam he hc μ hT hR hlam hρ

end DirichletWeylBound.OriginalExceptionalCubicAFE
