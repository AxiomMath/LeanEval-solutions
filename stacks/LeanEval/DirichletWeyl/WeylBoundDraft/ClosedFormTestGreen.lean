module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicClosedForm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ClosedFormTestGreen
open HyperbolicQuotient CompactQuotientL2 WeightedGradientL2
open WeightedCompactPoincare CompactQuotientGreen CompactEuclideanGreen MobiusLaplacian
open AutomorphicClosedForm AutomorphicDirichletForm
open MeasureTheory
open scoped Topology
variable {q : ℕ} (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)

/-- The literal negative hyperbolic differential Laplacian of a genuine compact Poincaré test. -/
def differential (φ : SmoothSeed) : UpperHalfPlane → ℂ := Delta (wseries ρ φ.val)

theorem differential_formula (φ : SmoothSeed) (z : UpperHalfPlane) :
    differential ρ φ z = (z.im : ℂ)^2 *
      -(D (D (coord (wseries ρ φ.val)) 1) 1 z +
        D (D (coord (wseries ρ φ.val)) Complex.I) Complex.I z) := rfl

/-- Actual locally finite derivative commutation, already proved for the full weighted sum. -/
theorem differential_eq_series (φ : SmoothSeed) :
    differential ρ φ = wseries ρ (hypLap φ.val) :=
  funext (Delta_wseries ρ φ.property.1 φ.property.2)

theorem differential_equivariant (φ : SmoothSeed) (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    differential ρ φ (g • z) = ρ g * differential ρ φ z := by
  rw [differential_eq_series]
  exact wseries_smul ρ _ g z

include hρ in
/-- Square integrability of the actual differential expression is proved by compact seed support. -/
theorem differential_memLp (φ : SmoothSeed) :
    MemLp (differential ρ φ) 2 (volume.restrict (gamma0Domain q)) := by
  rw [differential_eq_series]
  exact wseries_memLp ρ hρ (CompactPoincareLaplacian.support_hypLap φ.property.1)
    (CompactPoincareLaplacian.smooth_hypLap φ.property.2).continuous

/-- Its genuine quotient L² class is the previously defined compact Laplacian class. -/
theorem lapValue_ae (φ : SmoothSeed) :
    (lapValue ρ hρ φ : UpperHalfPlane → ℂ) =ᵐ[volume.restrict (gamma0Domain q)] differential ρ φ := by
  rw [differential_eq_series]
  exact (wseries_memLp ρ hρ (CompactPoincareLaplacian.support_hypLap φ.property.1)
    (CompactPoincareLaplacian.smooth_hypLap φ.property.2).continuous).coeFn_toLp

/-- Green's identity extends to every closed form vector by genuine graph-norm test density. -/
theorem closed_green (φ : SmoothSeed) (v : FormDomain ρ hρ) :
    closedEnergy ρ hρ (testInclusion ρ hρ (ofSeed ρ hρ φ)) v =
      inner ℂ (inclusion ρ hρ v) (lapValue ρ hρ φ) := by
  have ho (f : WeightedTestForm.testDomain ρ hρ) :
      closedEnergy ρ hρ (testInclusion ρ hρ (ofSeed ρ hρ φ)) (testInclusion ρ hρ f) =
        inner ℂ (inclusion ρ hρ (testInclusion ρ hρ f)) (lapValue ρ hρ φ) := by
    rw [energy_test, form, domainGradient_ofSeed]
    change inner ℂ (gradient ρ hρ (representative ρ hρ f)) (gradient ρ hρ φ) = _
    rw [green_inner, value_representative]
    rfl
  have he := (tests_dense_graphNorm ρ hρ).equalizer
    (show Continuous (fun v : FormDomain ρ hρ =>
      closedEnergy ρ hρ (testInclusion ρ hρ (ofSeed ρ hρ φ)) v) from
        (closedGradient ρ hρ).continuous.inner continuous_const)
    ((inclusion ρ hρ).continuous.inner (continuous_const (y := lapValue ρ hρ φ)))
    (funext ho)
  exact congrFun he v

end DirichletWeylBound.ClosedFormTestGreen
