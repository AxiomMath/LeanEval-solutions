module
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CommonSeedMinusKernel
open Complex MeasureTheory Set
open scoped ComplexConjugate

/-- The literal compact-seed opposite-sign universal geometric integrand, with unit-period phase. -/
def integrand (φ ψ : ℝ→ℂ) (X y v : ℝ) : ℂ :=
  φ y*conj (Complex.exp (2*Real.pi*I*(((-v+X^2*v/(v^2+y^2)):ℝ):ℂ))*
    ψ (X^2*y/(v^2+y^2)))/(y:ℂ)^2

/-- The literal opposite-sign universal positive-height geometric kernel. -/
def value (φ ψ : ℝ→ℂ) (X : ℝ) : ℂ := ∫y in Ioi (0:ℝ),∫v : ℝ,integrand φ ψ X y v

end DirichletWeylBound.CommonSeedMinusKernel
