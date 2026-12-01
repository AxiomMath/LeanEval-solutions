module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.Setup
public import StacksFrontier.AlgebraicGeometry.Curves.AffineLineBasicOpenCurve
public import Mathlib.FieldTheory.Finite.GaloisField

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Curve Kummer sheaf, setup: the curve `C°_x = 𝔸¹ ∖ {0, 1, 1/x}` over `𝔽_{p^N}`

Curve transposition of `Sheaf/Setup.lean`.  For `x ∈ k := 𝔽_{p^N}` the ring
`A_x = k[w][1/(w (w-1) (x w - 1))]`, the curve `C°_x = Spec A_x` over `k`, its big étale site,
a geometric base point and a compactification (Nagata).  Note that `curvePoly x ≠ 0` for every
`x` (the factor `x w - 1` is nonzero), so no hypothesis on `x` is needed at this level.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.Curve

variable {p : ℕ} [Fact p.Prime] {N : ℕ} [NeZero N]

/-- `w (w-1) (x w - 1) ∈ k[w]`. -/
def curvePoly (x : GaloisField p N) : (GaloisField p N)[X] :=
  Polynomial.X * (Polynomial.X - 1) * (Polynomial.C x * Polynomial.X - 1)

theorem curvePoly_ne_zero (x : GaloisField p N) : curvePoly x ≠ 0 := by
  unfold curvePoly
  refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_
  · intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  · intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this

/-- The coordinate ring `k[w][1/(w(w-1)(xw-1))]` of `C°_x`. -/
abbrev curveRing (x : GaloisField p N) : Type := Localization.Away (curvePoly x)

/-- The curve `C°_x`. -/
abbrev curveScheme (x : GaloisField p N) : Scheme := Spec (.of (curveRing x))

/-- The structure morphism `C°_x ⟶ Spec k`. -/
abbrev curveHom (x : GaloisField p N) : curveScheme x ⟶ Spec (.of (GaloisField p N)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (GaloisField p N) (curveRing x)))

/-- The big étale site containing `C°_x`. -/
abbrev curveSite (x : GaloisField p N) : BigEtaleSite.{0} := BigEtaleSite.containing (curveScheme x)

/-- `C°_x` as an object of `curveSite x`. -/
abbrev curveObj (x : GaloisField p N) : (curveSite x).Scheme :=
  ⟨curveScheme x, BigEtaleSite.contains_containing _⟩

section Instances

variable (x : GaloisField p N)

instance : IsDomain (curveRing x) :=
  Stacks.GenericFiniteEtale.isDomain_away _ (curvePoly_ne_zero x)

instance : ConnectedSpace (curveScheme x) := inferInstance

instance : IsNoetherian (curveScheme x) := by
  have : IsNoetherianRing (curveRing x) := inferInstance
  infer_instance

instance : SmoothOfRelativeDimension 1 (curveHom x) :=
  Stacks.GenericFiniteEtale.smoothOfRelativeDimension_specMap_away _ (curvePoly x)

instance : LocallyOfFiniteType (curveHom x) := inferInstance
instance : QuasiCompact (curveHom x) := inferInstance
instance : IsSeparated (curveHom x) := inferInstance

/-- A geometric base point of `C°_x`. -/
def curveBase : GeometricPoint (curveScheme x) :=
  (curveScheme x).algClosedPoint (Classical.arbitrary _)

/-- A compactification of `C°_x → Spec k` (Nagata). -/
def curveComp : CompactificationOf (Over.mk (curveHom x)) :=
  Classical.choice IsCofiltered.nonempty

end Instances

/-- `#𝔽_{p^N} = p ^ N`. -/
theorem card_galoisField_eq [Fintype (GaloisField p N)] :
    Fintype.card (GaloisField p N) = p ^ N := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p N (NeZero.ne N)

/-- The three units `w, w - 1, x w - 1` of `A_x`. -/
def unitElt (x : GaloisField p N) (i : Fin 3) : curveRing x :=
  algebraMap (GaloisField p N)[X] _ (![Polynomial.X, Polynomial.X - 1,
      Polynomial.C x * Polynomial.X - 1] i)

theorem isUnit_unitElt (x : GaloisField p N) (i : Fin 3) : IsUnit (unitElt x i) := by
  have hu : IsUnit (algebraMap (GaloisField p N)[X] (curveRing x) (curvePoly x)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have key : ∀ q r : (GaloisField p N)[X], curvePoly x = q * r →
      IsUnit (algebraMap (GaloisField p N)[X] (curveRing x) q) := by
    intro q r h
    rw [congrArg (algebraMap (GaloisField p N)[X] (curveRing x)) h, map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  fin_cases i
  · exact key Polynomial.X ((Polynomial.X - 1) * (Polynomial.C x * Polynomial.X - 1))
      (by simp only [curvePoly]; ring)
  · exact key (Polynomial.X - 1) (Polynomial.X * (Polynomial.C x * Polynomial.X - 1))
      (by simp only [curvePoly]; ring)
  · exact key (Polynomial.C x * Polynomial.X - 1) (Polynomial.X * (Polynomial.X - 1))
      (by simp only [curvePoly]; ring)

end DirichletWeylBound.CharSum.Curve
