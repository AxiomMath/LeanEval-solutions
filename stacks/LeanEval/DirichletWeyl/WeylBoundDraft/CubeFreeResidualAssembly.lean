module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreePrimitiveModulus
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreeMomentSigns
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalOddResidualSign

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CubeFreeResidualAssembly
open Complex

/-- Exact LOW residual cases: the odd nonquadratic branch is proved internally;
only quadratic characters and the primitive nonquadratic four-times-odd branch remain. -/
theorem low
    (hquadratic : ∀ (q : ℕ) [NeZero q],q.IsCubeFree'→∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive→χ≠1→χ^2=1→∀ T : ℝ,∀ hT : 0<T,0≤(NaturalLowReduction.residual χ T hT).re)
    (hfour : ∀ (m : ℕ) [NeZero m],m.IsCubeFree'→Odd m→∀ χ : DirichletCharacter ℂ (4*m),
      χ.IsPrimitive→χ≠1→χ^2≠1→∀ T : ℝ,∀ hT : 0<T,0≤(NaturalLowReduction.residual χ T hT).re) :
    CubeFreeMomentSigns.LowResidualNonnegative := by
  intro q _ hq χ hp hn T hT
  by_cases hsq : χ^2=1
  · exact hquadratic q hq χ hp hn hsq T hT
  rcases CubeFreePrimitiveModulus.cases hq χ hp with ho|⟨m,hom,hm,he,_⟩
  · exact OriginalOddResidualSign.low χ hq ho hp hsq T hT
  · subst q
    have : NeZero m := ⟨fun hz=>NeZero.ne (4*m) (by rw [hz,mul_zero])⟩
    exact hfour m hm hom χ hp hn hsq T hT

/-- Exact SHORT residual cases: the odd nonquadratic branch is proved internally;
only quadratic characters and the primitive nonquadratic four-times-odd branch remain. -/
theorem short
    (hquadratic : ∀ (q : ℕ) [NeZero q],q.IsCubeFree'→∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive→χ≠1→χ^2=1→∀ T Δ : ℝ,∀ hΔ : 1≤Δ,∀ hT : Δ^2≤T,0≤(NaturalShortReduction.residual χ T Δ hΔ hT).re)
    (hfour : ∀ (m : ℕ) [NeZero m],m.IsCubeFree'→Odd m→∀ χ : DirichletCharacter ℂ (4*m),
      χ.IsPrimitive→χ≠1→χ^2≠1→∀ T Δ : ℝ,∀ hΔ : 1≤Δ,∀ hT : Δ^2≤T,0≤(NaturalShortReduction.residual χ T Δ hΔ hT).re) :
    CubeFreeMomentSigns.ShortResidualNonnegative := by
  intro q _ hq χ hp hn T Δ hΔ hT
  by_cases hsq : χ^2=1
  · exact hquadratic q hq χ hp hn hsq T Δ hΔ hT
  rcases CubeFreePrimitiveModulus.cases hq χ hp with ho|⟨m,hom,hm,he,_⟩
  · exact OriginalOddResidualSign.short χ hq ho hp hsq T Δ hΔ hT
  · subst q
    have : NeZero m := ⟨fun hz=>NeZero.ne (4*m) (by rw [hz,mul_zero])⟩
    exact hfour m hm hom χ hp hn hsq T Δ hΔ hT

end DirichletWeylBound.CubeFreeResidualAssembly
