module
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GaussTwist
variable {q : ℕ} [NeZero q]

/-- The standard positive-phase Gauss sum at the actual modulus. -/
def tau (χ : DirichletCharacter ℂ q) : ℂ := gaussSum χ ZMod.stdAddChar

/-- The literal finite additive Gauss twist, with the inverse character and zero extension. -/
def sum (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑ a : ZMod q, χ⁻¹ a * F (((a.val:ℝ)/(q:ℝ)) +ᵥ z)

/-- The genuine Gauss-normalized twist of the original function. -/
def apply (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  (tau χ⁻¹)⁻¹ * sum χ F z

end DirichletWeylBound.GaussTwist
