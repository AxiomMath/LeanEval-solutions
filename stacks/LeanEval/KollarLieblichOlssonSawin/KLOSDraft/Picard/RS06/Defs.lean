module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
public import StacksFrontier.AlgebraicGeometry.Properties.Regular
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic

set_option maxSynthPendingDepth 3

/-!
# Definitions for the Ravindra–Srinivas cluster (`rs06_algClosed`)

See `blueprint/B-rs06.md`.  Everything is phrased with `KLOS.Div` (functions on codimension-one
points) so that the nodes only talk about Weil divisors:

* `IsRegularPt X x`: `x` has a regular open neighbourhood;
* `IsResolution f π`: `π : X̃ ⟶ X` is a projective resolution of singularities of the normal
  variety `X`, an isomorphism over the regular locus;
* `IsExceptional π y`, `strictTransform π D`, `Div.IsExcSupp`, `Div.IsPointSupp`: exceptional prime
  divisors, the strict transform of a Weil divisor of `X`, divisors supported on exceptional
  (resp. point-contracted) prime divisors;
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Lefschetz.RS06

variable {k : Type u} [Field k] {X Xt : Scheme.{u}}

/-- `x` has an open neighbourhood which is a regular scheme (the stalk at `x` is a regular local
ring; for varieties over a field the regular locus is open). -/
def IsRegularPt (X : Scheme.{u}) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ AlgebraicGeometry.IsRegular U.toScheme

/-- `π : X̃ ⟶ X` is a (projective) resolution of singularities of the variety `X` over `k`:
`X̃` is a smooth projective integral `k`-scheme, `π` is proper, birational, and an isomorphism over
every regular open subscheme of `X`. -/
structure IsResolution (f : X ⟶ Spec (.of k)) (π : Xt ⟶ X) : Prop where
  isIntegral : IsIntegral Xt
  isLocallyNoetherian : IsLocallyNoetherian Xt
  smooth : Smooth (π ≫ f)
  projective : IsProjectiveHom (π ≫ f)
  isProper : IsProper π
  dominant : IsDominant π
  birational : IsBirational π
  iso_over_regular : ∀ U : X.Opens, AlgebraicGeometry.IsRegular U.toScheme → IsIso (π ∣_ U)

section Exceptional

variable (π : Xt ⟶ X)

/-- A codimension-one point of `X̃` is `π`-exceptional if `π` does not send it to a
codimension-one point of `X`. -/
def IsExceptional (y : CodimOne Xt) : Prop := coheight (π y.1) ≠ 1

/-- The strict transform `D̃` of a Weil divisor `D` of `X`: `D̃(y) = D(π y)` if `π y` has
codimension one, and `0` on exceptional prime divisors. -/
def strictTransform (D : Div X) : Div Xt := fun y =>
  if h : coheight (π y.1) = 1 then D ⟨π y.1, h⟩ else 0

end Exceptional

end KLOS.Lefschetz.RS06

namespace KLOS.Div

variable {X Xt : Scheme.{u}} (π : Xt ⟶ X)

/-- The divisor `E` on `X̃` is supported on `π`-exceptional prime divisors. -/
def IsExcSupp (E : Div Xt) : Prop :=
  ∀ y, E y ≠ 0 → KLOS.Lefschetz.RS06.IsExceptional π y

/-- The divisor `E` on `X̃` is supported on prime divisors that `π` contracts to closed points. -/
def IsPointSupp (E : Div Xt) : Prop :=
  ∀ y, E y ≠ 0 → IsClosed ({π y.1} : Set X)

end KLOS.Div

end
