module

public import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.JacobianParametrization
public import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.AbelBundle.ProjectiveBundle
public import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.PicardZeroAbelianVariety
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertSymmetricPower
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeProperCurve

set_option maxSynthPendingDepth 3

/-!
# Setup for the universal property of the Jacobian (node AV-E)

Everything is phrased in the `Stacks.RigidifiedPicard` framework: `(X, f, σ)` a pointed smooth
proper geometrically irreducible curve over a field `k`, and `J` a group scheme with
`yonedaGrp.obj J ≅ functorZero f hdim σ hσ` (i.e. `J` represents `Pic⁰_{X/k,σ}`).

* `abelJacobi`: `x ↦ [x] - [σ]`, the Abel–Jacobi morphism `X ⟶ J` (the case `n = 1` of
  `Stacks.RigidifiedPicard.abelPowerHom`).
* `thetaSigma d`: the class of `𝒪(d σ)` on `X`.
* `abelHilb d : Hilb^d ⟶ J`: the Abel morphism of degree `d` with `θ = 𝒪(dσ)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.RigidifiedPicard

universe u

namespace KLOS.AV

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [Smooth f] [GeometricallyIrreducible f] [SmoothOfRelativeDimension 1 f]
  (hdim : ∀ s, topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _)

/-- The curve as the first fibre power. -/
def toFibrePowerOne : Over.mk f ⟶ fibrePower f 1 :=
  Pi.lift fun _ => 𝟙 _

variable {J : Grp (Over (Spec (.of k)))} (e : yonedaGrp.obj J ≅ functorZero f hdim σ hσ)

/-- **The Abel–Jacobi morphism** `X ⟶ J`, `x ↦ [x] - [σ]`. -/
def abelJacobi : Over.mk f ⟶ J.X :=
  toFibrePowerOne f ≫ abelPowerHom f hdim σ hσ e 1

end KLOS.AV

end
