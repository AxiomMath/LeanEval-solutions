module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticCompactGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticSynthesisLinear
open Complex AllCuspLogPackets CompactQuotientL2 CompactSmoothL2Tests
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual original compact synthesis followed by removal of the true constant projection. -/
def linear : (SingularCusp χ→space)→ₗ[ℂ] DomainL2 q :=
  ((ContinuousLinearMap.id ℂ (DomainL2 q)-QuadraticConstantProjection.projection q).toLinearMap).comp
    (AllCuspCompactSynthesis.synthesis χ)

lemma apply (g : SingularCusp χ→space) : linear χ g=AllCuspConstantSubtractedGram.synthesis χ g := rfl

lemma gram (hχ : χ^2=1) (g h : SingularCusp χ→space) :
    inner ℂ (linear χ g) (linear χ h)=(2*Real.pi)⁻¹ • AllCuspWeightedMatrix.form χ
      (fun i=>AllCuspWeightedCompactGram.weighted (g i))
      (fun i=>AllCuspWeightedCompactGram.weighted (h i)) := AllCuspQuadraticCompactGram.gram χ hχ g h

end DirichletWeylBound.AllCuspQuadraticSynthesisLinear
