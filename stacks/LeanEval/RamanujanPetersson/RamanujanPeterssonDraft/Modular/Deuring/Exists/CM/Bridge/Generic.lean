module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.CM.Bridge.Vanish
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic

set_option maxSynthPendingDepth 3

/-!
# The generic point attached to a rational map
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.CM

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate

variable {k : Type*} [Field k] (E : WeierstrassCurve.Affine k)

/-- The numerator of the Weierstrass equation at `(nX/dX, nY/dY)`, times `dX³ dY²`. -/
def eqPoly (nX dX nY dY : k[X][Y]) : k[X][Y] :=
  nY ^ 2 * dX ^ 3 + C (C E.a₁) * nX * nY * dX ^ 2 * dY + C (C E.a₃) * nY * dX ^ 3 * dY -
    (nX ^ 3 * dY ^ 2 + C (C E.a₂) * nX ^ 2 * dX * dY ^ 2 + C (C E.a₄) * nX * dX ^ 2 * dY ^ 2 +
      C (C E.a₆) * dX ^ 3 * dY ^ 2)

theorem eqPoly_eval {K : Type*} [Field K] [Algebra k K] (ψ : k[X][Y] →+* K)
    (hψ : ∀ a : k, ψ (C (C a)) = algebraMap k K a) (nX dX nY dY : k[X][Y])
    (hb : ψ dX ≠ 0) (hd : ψ dY ≠ 0) :
    ψ (eqPoly E nX dX nY dY) = 0 ↔
      (ψ nY / ψ dY) ^ 2 + algebraMap k K E.a₁ * (ψ nX / ψ dX) * (ψ nY / ψ dY) +
        algebraMap k K E.a₃ * (ψ nY / ψ dY) =
      (ψ nX / ψ dX) ^ 3 + algebraMap k K E.a₂ * (ψ nX / ψ dX) ^ 2 +
        algebraMap k K E.a₄ * (ψ nX / ψ dX) + algebraMap k K E.a₆ := by
  simp only [eqPoly, map_add, map_sub, map_mul, map_pow, hψ]
  have key : ψ nY ^ 2 * ψ dX ^ 3 + algebraMap k K E.a₁ * ψ nX * ψ nY * ψ dX ^ 2 * ψ dY +
      algebraMap k K E.a₃ * ψ nY * ψ dX ^ 3 * ψ dY -
      (ψ nX ^ 3 * ψ dY ^ 2 + algebraMap k K E.a₂ * ψ nX ^ 2 * ψ dX * ψ dY ^ 2 +
        algebraMap k K E.a₄ * ψ nX * ψ dX ^ 2 * ψ dY ^ 2 +
        algebraMap k K E.a₆ * ψ dX ^ 3 * ψ dY ^ 2) =
      ψ dX ^ 3 * ψ dY ^ 2 * ((ψ nY / ψ dY) ^ 2 + algebraMap k K E.a₁ * (ψ nX / ψ dX) *
        (ψ nY / ψ dY) + algebraMap k K E.a₃ * (ψ nY / ψ dY) -
        ((ψ nX / ψ dX) ^ 3 + algebraMap k K E.a₂ * (ψ nX / ψ dX) ^ 2 +
          algebraMap k K E.a₄ * (ψ nX / ψ dX) + algebraMap k K E.a₆)) := by
    field_simp
  rw [key, mul_eq_zero, sub_eq_zero]
  simp [hb, hd]

section

variable [IsAlgClosed k] [DecidableEq k] [E.IsElliptic]

/-- The evaluation at the generic point. -/
def evGen : k[X][Y] →+* E.FunctionField :=
  (algebraMap E.CoordinateRing E.FunctionField).comp (CoordinateRing.mk E)

theorem evGen_C_C (a : k) : evGen E (C (C a)) = algebraMap k E.FunctionField a :=
  algebraMap_mk_C_C E a

/-- The data `(nX, dX, nY, dY)` represent `ν` at the good points. -/
def Rep (ν : E.Point →+ E.Point) (B : Set k) (nX dX nY dY : k[X][Y]) : Prop :=
  ∀ x y (h : E.Nonsingular x y), x ∉ B → dX.evalEval x y ≠ 0 ∧ dY.evalEval x y ≠ 0 ∧
    ∃ h', ν (.some x y h) = .some (nX.evalEval x y / dX.evalEval x y)
      (nY.evalEval x y / dY.evalEval x y) h'

theorem exists_good_point {B : Set k} (hB : B.Finite) : ∃ x y, E.Nonsingular x y ∧ x ∉ B := by
  haveI : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨x, hx⟩ := hB.infinite_compl.nonempty
  obtain ⟨y, hy⟩ := exists_point_x E x
  exact ⟨x, y, hy, hx⟩

theorem evGen_denominators_ne_zero {ν : E.Point →+ E.Point} {B : Set k} (hB : B.Finite)
    {nX dX nY dY : k[X][Y]} (H : Rep E ν B nX dX nY dY) :
    evGen E dX ≠ 0 ∧ evGen E dY ≠ 0 := by
  obtain ⟨x, y, hxy, hx⟩ := exists_good_point E hB
  obtain ⟨h1, h2, -⟩ := H x y hxy hx
  have key : ∀ d : k[X][Y], d.evalEval x y ≠ 0 → evGen E d ≠ 0 := by
    intro d hd h0
    apply hd
    have : CoordinateRing.mk E d = 0 := by
      have := (IsFractionRing.injective E.CoordinateRing E.FunctionField)
        (a₁ := CoordinateRing.mk E d) (a₂ := 0) (by simpa [evGen] using h0)
      exact this
    have := evalEval_eq_of_mk_eq E hxy.1 (p := d) (q := 0) (by rw [this, map_zero])
    simpa using this
  exact ⟨key _ h1, key _ h2⟩

/-- Evaluation at a point of the affine plane. -/
def evPt (x y : k) : k[X][Y] →+* k :=
  (Polynomial.evalRingHom x).comp (Polynomial.evalRingHom (Polynomial.C y))

theorem evPt_apply (x y : k) (p : k[X][Y]) : evPt x y p = p.evalEval x y := rfl

theorem equation_generic {ν : E.Point →+ E.Point} {B : Set k} (hB : B.Finite)
    {nX dX nY dY : k[X][Y]} (H : Rep E ν B nX dX nY dY) :
    (E⁄E.FunctionField).toAffine.Equation (evGen E nX / evGen E dX) (evGen E nY / evGen E dY) := by
  obtain ⟨hb, hd⟩ := evGen_denominators_ne_zero E hB H
  have hz : CoordinateRing.mk E (eqPoly E nX dX nY dY) = 0 := by
    refine coordinateRing_mk_eq_zero_of_vanish E hB _ fun x y hxy hx => ?_
    have hns : E.Nonsingular x y := equation_iff_nonsingular.mp hxy
    obtain ⟨h1, h2, h', -⟩ := H x y hns hx
    have := (eqPoly_eval E (evPt x y) (fun a => by simp [evPt]) nX dX nY dY
      (by simpa [evPt_apply] using h1) (by simpa [evPt_apply] using h2)).mpr
    rw [evPt_apply] at this
    apply this
    have := h'.1
    rw [equation_iff] at this
    simpa [evPt_apply] using this
  have hz' : evGen E (eqPoly E nX dX nY dY) = 0 := by simp [evGen, hz]
  have := (eqPoly_eval E (evGen E) (evGen_C_C E) nX dX nY dY hb hd).mp hz'
  rw [equation_iff]
  simpa [WeierstrassCurve.baseChange] using this

end

end RamanujanPetersson.CM
