module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing

set_option maxSynthPendingDepth 3

/-!
# Weil divisors as functions on codimension-one points, and principal divisors

For a scheme `X`, a *divisor* here is any function `{x : X // coheight x = 1} → ℤ` on the points of
codimension one (the generic points of prime divisors). This is purely topological data: a
homeomorphism transports it (`KLOS.Div.map`). A divisor is *principal* if it is `x ↦ ord_x f` for a
nonzero rational function `f` (Mathlib's `Scheme.ord`). Two divisors are linearly equivalent iff
their difference is principal; finiteness of supports is automatic for principal divisors and is
never needed in the statements.

The *divisorial structure* hypothesis of KLOS Theorem 1.5.1 is `KLOS.PreservesPrincipal φ`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS

/-- The points of codimension one of a scheme. -/
abbrev CodimOne (X : Scheme.{u}) : Type u := {x : X // coheight x = 1}

/-- A (not necessarily finitely supported) Weil divisor: an integer on each codimension-one point. -/
abbrev Div (X : Scheme.{u}) : Type u := CodimOne X → ℤ

/-- A divisor is principal if it is the divisor `x ↦ ord_x f` of a nonzero rational function. -/
def IsPrincipal (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] (D : Div X) : Prop :=
  ∃ f : X.functionField, f ≠ 0 ∧ ∀ x : CodimOne X, X.ord f x.1 = D x

/-- Linear equivalence of divisors: the difference is principal. -/
def LinEquiv (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] (D D' : Div X) : Prop :=
  IsPrincipal X (D - D')

/-- A homeomorphism of schemes is an isomorphism of the specialization orders on points. -/
def homeoOrderIso {X Y : Scheme.{u}} (φ : X ≃ₜ Y) : X ≃o Y where
  toEquiv := φ.toEquiv
  map_rel_iff' {a b} := by
    change φ b ⤳ φ a ↔ b ⤳ a
    exact (φ.isInducing.specializes_iff).symm.symm

/-- A homeomorphism of schemes preserves coheight, hence codimension-one points. -/
def codimOneEquiv {X Y : Scheme.{u}} (φ : X ≃ₜ Y) : CodimOne X ≃ CodimOne Y :=
  (φ.toEquiv.subtypeEquiv fun x => by
    rw [← coheight_orderIso (homeoOrderIso φ) x]; rfl)

theorem codimOneEquiv_apply {X Y : Scheme.{u}} (φ : X ≃ₜ Y) (x : CodimOne X) :
    (codimOneEquiv φ x).1 = φ x.1 :=
  rfl

/-- Transport of divisors along a homeomorphism. -/
def Div.map {X Y : Scheme.{u}} (φ : X ≃ₜ Y) (D : Div X) : Div Y :=
  D ∘ (codimOneEquiv φ).symm

/-- The homeomorphism `φ` preserves linear equivalence of divisors (KLOS: an isomorphism of
divisorial structures). -/
def PreservesPrincipal {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (φ : X ≃ₜ Y) : Prop :=
  ∀ D : Div X, IsPrincipal X D ↔ IsPrincipal Y (D.map φ)

end KLOS

end
