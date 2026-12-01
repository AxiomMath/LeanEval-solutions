module
public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.WeightedCubicAlgebra

/-- Exact extraction of the arithmetic denominator from a weighted cusp product. -/
lemma normalized_cusp (ρ w v₁ v₂ a b d : ℂ) :
    ρ*(w*v₁*v₂)*a*b/d=(ρ*w)*(a*b/d*v₁*v₂) := by ring

/-- Exact selected-channel normalization keeps the test before its real density. -/
lemma normalized_selected (ρ w v₁ v₂ a b d : ℂ) :
    ρ*w*v₁*v₂*a*b/d=w*ρ*(a*b/d*v₁*v₂) := by ring

end DirichletWeylBound.WeightedCubicAlgebra
