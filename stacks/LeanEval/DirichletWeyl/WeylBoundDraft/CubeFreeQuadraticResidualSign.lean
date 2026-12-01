module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreePrimitiveModulus
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourResidualSign

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CubeFreeQuadraticResidualSign
open Complex MeasureTheory BoundaryFixedScalarExpansion
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : q.IsCubeFree') (hp : χ.IsPrimitive) (hn : χ≠1) (hsq : χ^2=1)
include hq hp hn hsq

/-- Every exact cube-free quadratic case has nonnegative original residual integral,
conditional only on the genuine full and selected density integrability. -/
theorem low (T : ℝ) (hF : Integrable (AllCuspInfiniteAFEDensity.low χ T))
    (hG : Integrable (InfiniteWeightedAFESpectral.sixth T χ)) :
    0≤(∫ t : ℝ,OddQuadraticResidualCriterion.lowDensity χ T t).re := by
  rcases CubeFreePrimitiveModulus.cases hq χ hp with ho|⟨m,hom,hm,he,h4⟩
  · let : ∀ ψ : DirichletCharacter ℂ q,Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A} :=
      fun ψ=>BoundaryFiniteAtoms.fintype ho χ ψ
    exact OddQuadraticResidualCriterion.low χ hq ho hp hsq hn T hF hG
  · subst q
    have : NeZero m := ⟨fun hz=>NeZero.ne (4*m) (by rw [hz,mul_zero])⟩
    exact FourResidualSign.low_quadratic h4 hm χ hp hsq T hF hG

/-- Every exact cube-free quadratic case has nonnegative original residual integral,
conditional only on the genuine full and selected density integrability. -/
theorem short (T Δ : ℝ) (hF : Integrable (AllCuspInfiniteAFEDensity.short χ T Δ))
    (hG : Integrable (InfiniteWeightedShortAFESpectral.sixth T Δ χ)) :
    0≤(∫ t : ℝ,OddQuadraticResidualCriterion.shortDensity χ T Δ t).re := by
  rcases CubeFreePrimitiveModulus.cases hq χ hp with ho|⟨m,hom,hm,he,h4⟩
  · let : ∀ ψ : DirichletCharacter ℂ q,Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A} :=
      fun ψ=>BoundaryFiniteAtoms.fintype ho χ ψ
    exact OddQuadraticResidualCriterion.short χ hq ho hp hsq hn T Δ hF hG
  · subst q
    have : NeZero m := ⟨fun hz=>NeZero.ne (4*m) (by rw [hz,mul_zero])⟩
    exact FourResidualSign.short_quadratic h4 hm χ hp hsq T Δ hF hG

end DirichletWeylBound.CubeFreeQuadraticResidualSign
