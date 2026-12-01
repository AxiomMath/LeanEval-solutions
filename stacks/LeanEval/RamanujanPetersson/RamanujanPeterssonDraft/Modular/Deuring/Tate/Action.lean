module

public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.EndomorphismField
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap

set_option maxSynthPendingDepth 3

/-!
# The action of `End_F(E)` on `E(F̄)` (node L10′-1)

`α ∈ Hom W W` acts on the points of the base change `W_{F̄}` through `(α.map (algebraMap F F̄)).pointMap`.
This file packages the action as a ring homomorphism `End_F(E) →+* AddMonoid.End E(F̄)`
(`mul` is `Hom.comp_pointMap` + `Hom.comp_map`, `add` is `Hom.add_pointMap` + `Hom.map_add`).
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti.Isogeny

variable {F : Type*} [Field F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]

/-- The points of the base change of `W` to `F̄`. -/
abbrev EPts (W : WeierstrassCurve F) : Type _ :=
  (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point

/-- **Node L10′-1.** The ring homomorphism `End_F(E) → End(E(F̄))`. -/
def endAct (W : WeierstrassCurve F) [W.IsElliptic] :
    Hom W.toAffine W.toAffine →+* AddMonoid.End (EPts W) where
  toFun α := (α.map (algebraMap F (AlgebraicClosure F))).pointMapHom
  map_one' := by
    refine AddMonoidHom.ext fun P => ?_
    show (Hom.map (1 : Hom W.toAffine W.toAffine) (algebraMap F (AlgebraicClosure F))).pointMapHom P = P
    rw [Hom.one_def, Hom.id_map, Hom.pointMapHom_apply, Hom.id_pointMap]
  map_mul' α β := by
    refine AddMonoidHom.ext fun P => ?_
    show (Hom.map (α * β) (algebraMap F (AlgebraicClosure F))).pointMapHom P =
      (α.map (algebraMap F (AlgebraicClosure F))).pointMapHom
        ((β.map (algebraMap F (AlgebraicClosure F))).pointMapHom P)
    rw [Hom.mul_def, Hom.comp_map, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
      Hom.pointMapHom_apply, Hom.comp_pointMap]
  map_zero' := by
    refine AddMonoidHom.ext fun P => ?_
    show (Hom.map (0 : Hom W.toAffine W.toAffine) (algebraMap F (AlgebraicClosure F))).pointMapHom P = 0
    rw [Hom.zero_map, Hom.pointMapHom_apply, Hom.zero_pointMap]
  map_add' α β := by
    refine AddMonoidHom.ext fun P => ?_
    show (Hom.map (α + β) (algebraMap F (AlgebraicClosure F))).pointMapHom P =
      (α.map (algebraMap F (AlgebraicClosure F))).pointMapHom P +
        (β.map (algebraMap F (AlgebraicClosure F))).pointMapHom P
    rw [Hom.map_add, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
      Hom.add_pointMap]

theorem endAct_apply (W : WeierstrassCurve F) [W.IsElliptic] (α : Hom W.toAffine W.toAffine)
    (P : EPts W) : endAct W α P = (α.map (algebraMap F (AlgebraicClosure F))).pointMap P :=
  Hom.pointMapHom_apply _ _

end RamanujanPetersson
