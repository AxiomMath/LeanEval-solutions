module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.CM.Bridge.Good
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Place
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Finrank

set_option maxSynthPendingDepth 3

/-!
# A function on the curve vanishing at almost all points is zero
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.CM

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate

variable {k : Type*} [Field k] [IsAlgClosed k] [DecidableEq k]
  (E : WeierstrassCurve.Affine k) [E.IsElliptic]

theorem coordinateRing_mk_eq_zero_of_vanish {B : Set k} (hB : B.Finite) (p : k[X][Y])
    (h : ∀ x y, E.Equation x y → x ∉ B → p.evalEval x y = 0) :
    CoordinateRing.mk E p = 0 := by
  by_contra hz
  set z := CoordinateRing.mk E p with hzdef
  set zL : E.FunctionField := algebraMap E.CoordinateRing E.FunctionField z
  have hfin := TauCeti.Place.finite_setOf_ord_ne_zero
    (WeierstrassCurve.Affine.isFunctionField (W := E)) zL
  haveI : Infinite k := IsAlgClosed.instInfinite
  choose y hy using exists_point_x E
  let S := {q : k × k | E.Equation q.1 q.2 ∧ q.1 ∉ B}
  haveI : Infinite S := by
    have hinfx : Infinite {x : k // x ∉ B} := (hB.infinite_compl).to_subtype
    refine Infinite.of_injective
      (fun x : {x : k // x ∉ B} => (⟨(x.1, y x.1), (hy x.1).1, x.2⟩ : S)) ?_
    intro a b hab
    have := congrArg (fun q : S => q.1.1) hab
    exact Subtype.ext this
  haveI hfin' := hfin.to_subtype
  haveI : Finite S := by
    refine Finite.of_injective
      (fun q : S => (⟨TauCeti.Place.ofPrime k E.FunctionField
        (CoordinateRing.pointPlace q.2.1), ?_⟩ : {P : TauCeti.Place k E.FunctionField | P.ord zL ≠ 0}))
      ?_
    · have hq := q.2
      have hmem : z ∈ (CoordinateRing.pointPlace q.2.1).asIdeal := by
        rw [CoordinateRing.pointPlace_asIdeal, hzdef]
        have := CoordinateRing.mk_mem_XYIdeal_iff (W := E) (x := q.1.1) (y := Polynomial.C q.1.2)
          (by have := q.2.1; rw [Affine.Equation] at this
              simpa [Polynomial.evalEval, Polynomial.eval_C] using this) p
        rw [this]
        simpa [Polynomial.evalEval, Polynomial.eval_C] using h _ _ q.2.1 q.2.2
      have hpos := (TauCeti.Place.ord_ofPrime_algebraMap_pos_iff_mem k E.FunctionField
        (CoordinateRing.pointPlace q.2.1) hz).mpr hmem
      exact hpos.ne'
    · intro a b hab
      have h1 := TauCeti.Place.ofPrime_injective k E.FunctionField (congrArg Subtype.val hab)
      rw [CoordinateRing.pointPlace_eq_iff] at h1
      exact Subtype.ext (Prod.ext h1.1 h1.2)
  exact not_finite S

end RamanujanPetersson.CM
