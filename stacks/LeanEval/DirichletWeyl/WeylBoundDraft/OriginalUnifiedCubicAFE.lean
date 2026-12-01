module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalMaassCubicAFE
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalExceptionalCubicAFE

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalUnifiedCubicAFE
open Complex EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]

/-- Actual ordinary or exceptional AFE weight, selected by the original Laplace eigenvalue. -/
def weight (χ : DirichletCharacter ℂ q) (j : ℕ) (lam x : ℝ) : ℂ :=
  if 1/4≤lam then GL2AFEWeight.weight χ j (OrdinaryMaassParameter.parameter lam) x
  else ExceptionalAFEWeight.weight χ j (ExceptionalMaassParameter.parameter lam) x

variable (χ : DirichletCharacter ℂ q)
  (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- The literal four-index actual cusp AFE term. No normalization of rho(1) is assumed. -/
def cubicTerm (p : EisensteinAFE.CubicIndex q) : ℂ :=
  let A := OriginalHeckeNormalization.coefficient χ u lam he
  A p.2.1.val*A (p.2.2.1.val*p.2.2.2.val)/
    ((p.1.val.val:ℂ)*(Real.sqrt ((p.2.1.val*p.2.2.1.val*p.2.2.2.val:ℕ):ℝ):ℂ))*
    weight χ 1 lam (p.2.1.val/q)*
    weight χ 2 lam (((p.1.val.val^2*p.2.2.1.val*p.2.2.2.val:ℕ):ℝ)/(q:ℝ)^2)

/-- Absolute convergence includes both original spectral branches and zero first coefficient. -/
lemma summable_norm (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    Summable (fun p => ‖cubicTerm χ u lam he p‖) := by
  by_cases h : 1/4≤lam
  · simpa only [cubicTerm,weight,ite_eq_left h] using
      OriginalMaassCubicAFE.absolute_convergence χ u lam he
  · simpa only [cubicTerm,weight,ite_eq_right h] using
      OriginalExceptionalCubicAFE.absolute_convergence χ u lam he hc (lt_of_not_ge h)

/-- The genuine even central L-cube is four times the absolutely convergent product-index sum. -/
theorem cubic_eq_four_tsum (hχ : χ.IsPrimitive)
    (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (μ : ℕ → ℝ)
    (hT : ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
      let : Fact p.Prime := ⟨hp⟩
      χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ u.val=(μ p:ℂ) • u.val)
    (hR : OriginalReflection.operator χ u.val=u.val) :
    OriginalTwistCompletion.LFunction χ u lam he 1 (1/2)^3 =
      4*∑'p : EisensteinAFE.CubicIndex q,cubicTerm χ u lam he p := by
  have hs := (summable_norm χ u lam he hc).of_norm
  rw [hs.tsum_prod]
  simp_rw [(hs.prod_factor _).tsum_prod,((hs.prod_factor _).prod_factor _).tsum_prod]
  by_cases h : 1/4≤lam
  · simpa only [cubicTerm,weight,ite_eq_left h] using
      OriginalMaassCubicAFE.cubic_eq_four_series χ hχ u lam he hc μ hT hR h
  · simpa only [cubicTerm,weight,ite_eq_right h] using
      OriginalExceptionalCubicAFE.cubic_eq_four_series χ hχ u lam he hc μ hT hR (lt_of_not_ge h)

end DirichletWeylBound.OriginalUnifiedCubicAFE
