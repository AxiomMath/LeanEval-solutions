module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalOrdinaryCompletion
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistAnalytic
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistIdentification
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalMaassHeckeRelation
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalMaassAFEConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalMaassCubicAFE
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

/-- Absolute convergence of the literal four-index expression, including zero first coefficient. -/
theorem absolute_convergence :
    let A := OriginalHeckeNormalization.coefficient χ u lam he
    let t := OrdinaryMaassParameter.parameter lam
    Summable (fun p : EisensteinAFE.CubicIndex q =>
      ‖A p.2.1.val*A (p.2.2.1.val*p.2.2.2.val)/
          ((p.1.val.val:ℂ)*(Real.sqrt ((p.2.1.val*p.2.2.1.val*p.2.2.2.val:ℕ):ℝ):ℂ))*
        GL2AFEWeight.weight χ 1 t (p.2.1.val/q)*
        GL2AFEWeight.weight χ 2 t (((p.1.val.val^2*p.2.2.1.val*p.2.2.2.val:ℕ):ℝ)/(q:ℝ)^2)‖) := by
  simpa only [GeneralGL2AFE.cubicTerm_eq] using
    OriginalMaassAFEConvergence.summable_norm_cubic χ u lam he (OrdinaryMaassParameter.parameter lam)

include hχ hc hT hR in
/-- Genuine ordinary original-even Maass cubic AFE, with the actual twist L-function,
actual normalized Fourier coefficients and the original two GL2 weights. -/
theorem cubic_eq_four_series_of_rho1_ne_zero (hlam : 1/4≤lam)
    (hρ : OriginalHeckeCoefficients.coefficient χ u lam he 1≠0) :
    let A := OriginalHeckeNormalization.coefficient χ u lam he
    let t := OrdinaryMaassParameter.parameter lam
    OriginalTwistCompletion.LFunction χ u lam he 1 (1/2)^3 =
      4*∑' d : {d : ℕ+ // d.val.Coprime q}, ∑' n1 : ℕ+, ∑' n2 : ℕ+, ∑' n3 : ℕ+,
        A n1.val*A (n2.val*n3.val)/
          ((d.val.val:ℂ)*(Real.sqrt ((n1.val*n2.val*n3.val:ℕ):ℝ):ℂ))*
        GL2AFEWeight.weight χ 1 t (n1.val/q)*
        GL2AFEWeight.weight χ 2 t (((d.val.val^2*n2.val*n3.val:ℕ):ℝ)/(q:ℝ)^2) := by
  obtain ⟨C,_hC,hA⟩ := OriginalNormalizedCoefficientGrowth.exists_bound χ u lam he
  have hA' : ∀ n : ℕ, 0<n →
      ‖OriginalHeckeNormalization.coefficient χ u lam he n‖≤C*(n:ℝ)^(2:ℝ) := by
    simpa only [Real.rpow_two] using hA
  exact GeneralGL2AFE.cubic_eq_four_series χ (OrdinaryMaassParameter.parameter lam)
    (OriginalTwistCompletion.LFunction χ u lam he 1)
    (OriginalTwistCompletion.completed χ u lam he 1)
    (OriginalHeckeNormalization.coefficient χ u lam he)
    (OriginalMaassHeckeRelation.relation χ u lam he μ hT hρ)
    (by norm_num : (0:ℝ)≤2) hA'
    (fun s hs => OriginalTwistLSeries.LFunction_eq_LSeries χ hχ u lam he hc μ hT
      1 (by simpa using hR) (by linarith) (by norm_num) hρ hs)
    (fun s hs => OriginalOrdinaryCompletion.completed_eq χ u lam he hlam hs)
    (OriginalTwistAnalytic.completed_differentiable χ u lam he hc 1 (by norm_num))
    (fun s => by simpa only [one_mul] using
      OriginalTwistAnalytic.functional_equation χ u lam he hc 1 (by norm_num) s)
    (GL2CompletionAdapter.growth_of_strip_bound
      (OriginalTwistAnalytic.strip_bound χ u lam he hc 1 (by norm_num)))

include hχ hc hT hR in
/-- The actual ordinary cubic AFE includes the geometric zero-first-coefficient branch. -/
theorem cubic_eq_four_series (hlam : 1/4≤lam) :
    let A := OriginalHeckeNormalization.coefficient χ u lam he
    let t := OrdinaryMaassParameter.parameter lam
    OriginalTwistCompletion.LFunction χ u lam he 1 (1/2)^3 =
      4*∑' d : {d : ℕ+ // d.val.Coprime q}, ∑' n1 : ℕ+, ∑' n2 : ℕ+, ∑' n3 : ℕ+,
        A n1.val*A (n2.val*n3.val)/
          ((d.val.val:ℂ)*(Real.sqrt ((n1.val*n2.val*n3.val:ℕ):ℝ):ℂ))*
        GL2AFEWeight.weight χ 1 t (n1.val/q)*
        GL2AFEWeight.weight χ 2 t (((d.val.val^2*n2.val*n3.val:ℕ):ℝ)/(q:ℝ)^2) := by
  by_cases hρ : OriginalHeckeCoefficients.coefficient χ u lam he 1=0
  · have hz := (OriginalTwistIdentification.zero_branch χ hχ u lam he hc μ hT
      1 (by simpa using hR) hρ).2.2 (1/2)
    have hA : OriginalHeckeNormalization.coefficient χ u lam he=0 := by
      funext n
      simp only [OriginalHeckeNormalization.coefficient,hρ,div_zero,Pi.zero_apply]
    simp only [hA,hz,zero_pow (by norm_num : (3:ℕ)≠0),Pi.zero_apply,zero_mul,
      zero_div,tsum_zero,mul_zero]
  · exact cubic_eq_four_series_of_rho1_ne_zero χ hχ u lam he hc μ hT hR hlam hρ

end DirichletWeylBound.OriginalMaassCubicAFE
